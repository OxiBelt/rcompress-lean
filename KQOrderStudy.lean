import RCompress.Formats.Zstd.Templates.Schedule.LogOrdering

open RCompress Zstd.Templates.Schedule

def main : IO Unit := do
  IO.println "blocks,spacing,marks,positions,assignments"
  for n in [0,1,2,7,12,20,24] do
    for stride in [1,2,3,4,5] do
      let xs := (List.range n).map (fun i => if i%stride == 0 then
        Job.mk 34 12 [48,49] else Job.mk 10 22 [50])
      let p := (solve xs).best none
      let positions := p.marks.map Mark.remaining
      let read := positions.reverse
      unless read == read.mergeSort && read.eraseDups.length == read.length &&
          positions.all (· < n) && read.length ≤ n do
        throw <| IO.userError "order"
      let slots := String.intercalate "+" (positions.map toString)
      let trees := String.intercalate "+" (p.marks.map (fun m => toString m.origin.val))
      IO.println s!"{n},{stride},{p.marks.length},{slots},{trees}"
