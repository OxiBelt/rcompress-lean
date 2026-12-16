import RCompress.Formats.Zstd.Templates.Schedule.ActiveOrigins
import RCompress.Formats.Zstd.Templates.Schedule.ActiveRows
import RCompress.Formats.Zstd.Templates.Schedule.ShiftedMarks

open RCompress Zstd.Templates.Schedule

def main : IO Unit := do
  IO.println "left,right,first,last,logLength,retained"
  let js := (List.range 20).map fun i => Job.mk 22 (6+i%16)
    (if i%5 == 0 then [] else [asOrigin (i/3),asOrigin 120])
  for i in [:js.length+1] do
    let x := js.take i
    let y := js.drop i
    let left := (loop x).view.best none
    let state := exitState none left.marks
    let right := (loop y).view.best state
    let marks := translate y.length left.marks ++ right.marks
    let sorted := marks.zip (marks.drop 1)
    unless sorted.all (fun (m,n) => decide (m.remaining > n.remaining)) &&
        exitState none marks == exitState state right.marks &&
        marks.length == left.marks.length+right.marks.length do throw <| IO.userError "link"
    let hi := marks.head?.map Mark.remaining |>.getD 99
    let lo := marks.getLast?.map Mark.remaining |>.getD 99
    IO.println s!"{x.length},{y.length},{hi},{lo},{marks.length},{(state.map Fin.val).getD 241}"
