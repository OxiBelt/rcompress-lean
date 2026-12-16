import RCompress.Formats.Zstd.Templates.Schedule.ScheduleVectors
import RCompress.Formats.Zstd.Templates.Schedule.PacketPlans

open RCompress Zstd Templates Templates.Schedule

def main : IO Unit := do
  IO.println "batches,blocks,body,markers,retained"
  for n in [1,2,3,5,13,29] do
    let parts : Batches := (List.range n).map fun i =>
      match i%5 with
      | 0 => [spike 240]
      | 1 => [[],spike 240]
      | 2 => [[65,128],spike 1,spike 5]
      | 3 => [spike 5,spike 5,[255]]
      | _ => [spike 240,spike 240]
    let mut state : State := none
    let mut body : Bytes := []
    let mut carried := 0
    for (p,i) in parts.zipIdx do
      let (bs,t) := packet state p (i+1 == parts.length)
      body := body ++ Group.body bs
      if state == t then carried := carried+1
      state := t
    let blocks := process none parts
    let xs := parts.flatten.flatten
    unless body == Group.body blocks && body.length == bill none parts &&
        readSeriesFast (Group.profile .rfc) xs.length (wrap blocks) == some xs do
      throw <| IO.userError "packet"
    IO.println s!"{n},{blocks.length},{body.length},{(blocks.filter Block.last).length},{carried}"
