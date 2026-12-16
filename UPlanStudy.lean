import RCompress.Formats.Zstd.Reverse.MergeProgram

open RCompress LZ Wave Zstd Backward.Fuse

def main : IO Unit := do
  IO.println "d,x,y,cap,width,unique_before,unique_after,old_min,new_min"
  for d in [1,2,3,4] do
    for x in [3,4] do
      for y in [3,4] do
        let paths := [Token.copy d x,Token.copy d y]
        for cap in [d,2*d] do
          for w in [2,4,8] do
            let plans (ts : List Token) := (Rebase.routes cap ts [Direct.mode w]).eraseDups
            let old := plans paths
            let new := plans (fold paths)
            let before := Direct.Period.cost w cap paths
            let after := Direct.Period.cost w cap (fold paths)
            unless old.all new.contains && (old.map List.length).min? == some before &&
                (new.map List.length).min? == some after do
              throw <| IO.userError "transport"
            IO.println s!"{d},{x},{y},{cap},{w},{old.length},{new.length},{before},{after}"
