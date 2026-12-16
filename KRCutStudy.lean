import RCompress.Formats.Zstd.Templates.Schedule.Robust.SparseDecision

open RCompress Zstd Templates Templates.Schedule Templates.Schedule.Robust

def main : IO Unit := do
  IO.println "jobs,width,active,all,sparse,selected,height,next,extra,risk"
  for n in [0,1,2,3,7,15,16,23,63,127,513] do
    for width in [0,1,2,3,8,16] do
      let js := (List.range n).map fun i =>
        Job.mk (18+i%9) 9 ((List.finRange 241).drop (i%225) |>.take width)
      let s : State := some 15
      let l := run s js
      let q := compareExits s js l
      let full := rank (relative l.view) states
      let m := (candidates s js).length
      unless m == min (n*width+1) 242 && q.limit == full.limit &&
          q.added == full.added && q.decision == full.decision do throw <| IO.userError "subset"
      IO.println s!"{n},{width},{work js},242,{(pool s js).length},{m},{q.height},{q.next},{q.added},{q.limit}"
