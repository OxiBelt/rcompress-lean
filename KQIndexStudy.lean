import RCompress.Formats.Zstd.Templates.Schedule.CandidatePatch

open RCompress Zstd.Templates.Schedule
def main : IO Unit := do
  IO.println "start,width,edits,distinct,checked"
  let table := (List.finRange 241).toArray.map (fun a => Ticket.mk (a.val+1) [])
  for i in [0,1,110,224,225,239,240] do
    for w in [0,1,7,8,16,17] do
      let xs := ((List.finRange 241).drop i).take w
      let keys := xs++xs.reverse
      let edits := keys.map (fun a => (a,Ticket.mk (1000+a.val) []))
      let after := patch table edits
      for a in List.finRange 241 do
        let price := (get after a).saved
        unless price == (if xs.contains a then 1000 else 1)+a.val do
          throw <| IO.userError "slot"
      IO.println s!"{i},{w},{edits.length},{xs.length},{after.size}"
