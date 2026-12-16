import RCompress.Formats.Zstd.Templates.Schedule.Robust.RealContinuations

open RCompress Zstd Templates Templates.Schedule Templates.Schedule.Robust

def main : IO Unit := do
  IO.println "target,bytes,free,cold,discount,states,maximum"
  let states := none :: (List.finRange 241).map some
  for t in states do
    let j := gate t
    let f := (Schedule.loop [j]).view
    let mut hi := 0
    for s in states do
      let paid := price f s [j]
      unless paid == offset t+due s t do throw <| IO.userError "gate"
      hi := max hi paid
    let x := probe t
    let v := Schedule.frame [x]
    unless x.length ≤ 38 && readSeriesFast (Group.profile .rfc) x.length v == some x &&
        v.length == 6+offset t+credit t do throw <| IO.userError "witness"
    IO.println s!"{(t.map Fin.val).getD 241},{x.length},{offset t},{v.length-6},{credit t},{states.length},{hi}"
