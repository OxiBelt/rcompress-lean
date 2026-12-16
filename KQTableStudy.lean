import RCompress.Formats.Zstd.Templates.Schedule.ActiveRows

open RCompress Zstd.Templates.Schedule

def main : IO Unit := do
  IO.println "horizon,states,raw,common,marks,rows"
  for n in [0,1,2,3,4,8,16,32,48,64,96] do
    let js := (List.range n).map (fun i =>
      Job.mk (12+i*17%48) (9+i*5%24) (((List.finRange 241).drop (i*13%226)).take (i%17)))
    let l := loop js
    let model := solve js
    let states := none::(List.finRange 241).map some
    for s in states do
      unless l.view.best s == model.best s do throw <| IO.userError "path"
    IO.println s!"{n},{states.length},{baseline js},{l.base.saved},{l.base.marks.length},{l.rows.size}"
