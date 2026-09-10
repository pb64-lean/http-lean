"""Generate short-lived test-only credentials and run independent OpenSSL TLS interop."""

import http.server
import os
import pathlib
import ssl
import subprocess
import tempfile
import threading


def run(*args):
    subprocess.run(args, check=True, stdout=subprocess.PIPE, stderr=subprocess.PIPE)


class Handler(http.server.BaseHTTPRequestHandler):
    protocol_version = "HTTP/1.1"

    def do_PUT(self):
        body = self.rfile.read(int(self.headers["Content-Length"]))
        self.send_response(201)
        self.send_header("Content-Length", str(len(body)))
        self.end_headers()
        self.wfile.write(body)

    def do_DELETE(self):
        self.send_response(204)
        self.end_headers()

    def log_message(self, *_):
        pass


def main():
    root = pathlib.Path(os.environ["TEST_SRCDIR"]) / os.environ["TEST_WORKSPACE"]
    binary = root / "lean/network_bin"
    with tempfile.TemporaryDirectory(prefix="http-lean-tls-") as directory:
        work = pathlib.Path(directory)
        ca = str(work / "root.pem")
        key = str(work / "root.key")
        run("openssl", "req", "-new", "-x509", "-newkey", "ed25519", "-nodes",
            "-keyout", key, "-out", ca, "-days", "2", "-subj", "/CN=HTTP Lean Test CA",
            "-addext", "basicConstraints=critical,CA:TRUE",
            "-addext", "keyUsage=critical,keyCertSign,cRLSign")
        for name, purpose in (("server", "serverAuth"), ("client", "clientAuth")):
            pem, csr = str(work / f"{name}.pem"), str(work / f"{name}.csr")
            private = str(work / f"{name}.key")
            run("openssl", "req", "-new", "-newkey", "ed25519", "-nodes",
                "-keyout", private, "-out", csr, "-subj", f"/CN={name}",
                "-addext", "basicConstraints=critical,CA:FALSE",
                "-addext", "keyUsage=critical,digitalSignature",
                "-addext", f"extendedKeyUsage={purpose}",
                "-addext", "subjectAltName=DNS:localhost,IP:127.0.0.1")
            run("openssl", "x509", "-req", "-in", csr, "-CA", ca, "-CAkey", key,
                "-CAcreateserial", "-out", pem, "-days", "2", "-copy_extensions", "copy")
            run("openssl", "x509", "-in", pem, "-outform", "DER", "-out", str(work / f"{name}.der"))
            run("openssl", "pkey", "-in", private, "-outform", "DER", "-out", str(work / f"{name}-key.der"))
        subprocess.run([str(binary), ca, str(work / "server.der"),
                        str(work / "server-key.der"), str(work / "client.der"),
                        str(work / "client-key.der")], check=True, timeout=30)
        server = http.server.ThreadingHTTPServer(("127.0.0.1", 0), Handler)
        context = ssl.SSLContext(ssl.PROTOCOL_TLS_SERVER)
        context.minimum_version = ssl.TLSVersion.TLSv1_3
        context.maximum_version = ssl.TLSVersion.TLSv1_3
        context.set_alpn_protocols(["http/1.1"])
        context.load_cert_chain(str(work / "server.pem"), str(work / "server.key"))
        server.socket = context.wrap_socket(server.socket, server_side=True)
        thread = threading.Thread(target=server.serve_forever)
        thread.start()
        try:
            subprocess.run([str(binary), "external", f"https://127.0.0.1:{server.server_port}/", ca],
                           check=True, timeout=20)
        finally:
            server.shutdown()
            server.server_close()
            thread.join()


if __name__ == "__main__":
    main()
