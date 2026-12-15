import RCompress.Formats.Container.VarintRelay

open RCompress Wire Varint Varint.Stream
namespace JRelayStudy

def run (k : Nat) : IO Unit := do
  let mut complete := 0
  let mut more := 0
  let mut failed := 0
  let mut splits := 0
  let mut spent := 0
  let mut unread := 0
  for i in [:8] do
    let pending := (List.range k).map fun j =>
      UInt8.ofNat (128+(if i == 0 then 0 else if i == 1 then 127 else (i*47+j*91)%128))
    for v in [:256] do
      let bs := pending ++ [UInt8.ofNat v]
      let src := if i%2 == 0 then bs else bs++[201,4,11,12]
      let o := scanner.feed scanner.start src
      let r := Relay.feed Relay.start src
      let work := Relay.calls Relay.start src
      unless Relay.openWord r.1 == some o.1 && r.2 == o.2 && work+r.2.length == src.length &&
          work ≤ 9 && Relay.result r == (scanner.read src).map Relay.convert do
        throw <| IO.userError "status"
      match o.1 with
      | .reject => failed := failed+1
      | .need _ => more := more+1
      | .accept (n,raw) =>
        complete := complete+1
        unless field.run src == some (n,raw.length,r.2) && Terminal.read r.1 == (n,raw) do
          throw <| IO.userError "grammar"
      for t in [:src.length+1] do
        let (front,rest) := src.splitAt t
        unless Relay.packets Relay.start [[],front,[],rest,[]] == r do
          throw <| IO.userError "packet"
        splits := splits+1
      spent := spent+work
      unread := unread+r.2.length
  IO.println s!"{k},{complete},{more},{failed},{splits},{spent},{unread}"

end JRelayStudy

def main : IO Unit := do
  IO.println "leading,completed,pending,rejected,cuts,transfers,unread"
  for k in [:9] do JRelayStudy.run k
