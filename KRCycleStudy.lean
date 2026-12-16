import RCompress.Formats.Zstd.Templates.Schedule.Robust.AlternatingCharges

open RCompress Zstd Templates Templates.Schedule Templates.Schedule.Robust

open Cycle

def main : IO Unit := do
  IO.println "id,cap,entry,exit,plain,paid,risk,marks"
  for b in [:8] do
    let steps := [(none,buyHigh),(some 240,moveLow),(some 0,renew),(some 240,pad)]
    for ((s,xs),i) in steps.zipIdx do
      let js := jobs xs
      let r := withLimit s js b
      let p := send s xs b false
      let some (out,t) := Templates.loop (Group.ctx .rfc) (tracks s) [] xs.flatten.length p.emitted
        | throw <| IO.userError "transition"
      unless out == xs.flatten && t.tree.bind Huffman.Pairs.identify == p.state &&
          p.cost == r.cost && p.risk == r.risk do throw <| IO.userError "transfer"
      IO.println s!"{i},{b},{(s.map Fin.val).getD 241},{(p.state.map Fin.val).getD 241},{baseline js},{p.cost},{p.risk},{r.marks.length}"
