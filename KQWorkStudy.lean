import RCompress.Formats.Zstd.Templates.Schedule.WorkBound

open RCompress Zstd.Templates.Schedule
def main : IO Unit := do
  IO.println "jobs,width,active,dense,rows,marks,largest_delta"
  for n in [1,8,64,512,2048] do
    for w in [0,1,4,8,16] do
      let origins := List.finRange 241
      let js := (List.range n).map (fun i =>
        Job.mk (16+i%16) (18+i%7) ((origins.drop (i*5%226)).take w))
      let tab := loop js
      let active := work js
      let delta := ((origins.map (fun a =>
        (tab.view.best (some a)).saved-tab.base.saved)).max?).getD 0
      unless tab.rows.size == 241 && delta ≤ 14 && active ≤ n*w &&
          tab.base.marks.length ≤ n do throw <| IO.userError "space"
      IO.println s!"{n},{w},{active},{n*241},{tab.rows.size},{tab.base.marks.length},{delta}"
