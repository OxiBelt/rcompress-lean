import RCompress.Formats.Zstd.Joint.PairedRises

open RCompress Zstd Zstd.Joined.Stored Pair

def main : IO Unit := do
  IO.println "first,stop,horizon,last_key,counts,samples"
  for s in ([⟨1,2,by decide,by decide⟩,⟨3,8,by decide,by decide⟩,
      ⟨32,4096,by decide,by decide⟩,⟨128,32512,by decide,by decide⟩] : List Shape) do
    for h in [0,1,s.first,s.stop-s.first,s.stop-1,s.stop,s.stop+1] do
      let mut check := 0
      for x in [:s.stop+2] do
        let k := key s h x
        unless k ≤ min h s.stop && key s h (s.stop-k) == k do throw <| IO.userError "range"
        let ps := [0,1,h,k,k-1,s.first-x,s.stop-x]
        for p in ps do
          if p > h then continue
          unless bill s (x+p) - bill s x == signal s k p do throw <| IO.userError "signal"
          check := check+1
      IO.println s!"{s.first},{s.stop},{h},{min h s.stop},{s.stop+2},{check}"
