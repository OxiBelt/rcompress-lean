import RCompress.Formats.Zstd.Joint.ExactClasses

open RCompress Zstd Zstd.Joined.Stored

def main : IO Unit := do
  IO.println "meter,horizon,ordinary_top,has_extra,classes,all_counts,live_bound"
  for (k,id) in ([.raw,.constant,.sequences] : List Kind).zipIdx do
    for h in [0,1,8,31,32,127,128,4064,4094,4095,4096,32384,32511,32512,131072] do
      let classes := k.classes h
      let t := k.top h
      let mut slots := Array.replicate (t+2) false
      for x in [:k.shape.stop+1] do
        let tag := k.code h x
        let idx := tag.getD (t+1)
        if idx ≥ slots.size then throw <| IO.userError "slot"
        slots := slots.set! idx true
      let reps := slots.toList.count true
      unless reps == classes.length &&
          classes.all (fun tag => k.code h (k.witness tag) == tag) do
        throw <| IO.userError "image"
      IO.println s!"{id},{h},{t},{k.exceptional h},{reps},{k.shape.stop+1},{3*h+1}"
