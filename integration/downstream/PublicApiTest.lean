import HttpLean

def main : IO Unit := do
  let peer : HttpLean.Connector := fun _ _ => pure (.ok {
    send := fun _ _ => pure (.ok ())
    recv := fun _ => pure (.ok (some "HTTP/1.1 200 OK\r\nContent-Length: 2\r\n\r\n{}".toUTF8))
    close := pure ()
  })
  let client ← HttpLean.Client.createWith peer { maximumResponseBytes := 2 }
  try
    match ← client.send { url := "https://consumer.test/", headers := #[("accept", "application/json")] } with
    | .error error => throw (IO.userError (toString error))
    | .ok response =>
        unless response.status == 200 && response.body == "{}".toUTF8 do
          throw (IO.userError "downstream response mismatch")
  finally client.close
  let router : HttpLean.Server.Router := { routes := #[
    HttpLean.Server.route "GET" HttpLean.Server.Path.root
      (fun _ _ => pure (HttpLean.Server.json 200 (42 : Nat)))
  ] }
  unless router.routes.size == 1 do throw (IO.userError "downstream route mismatch")
