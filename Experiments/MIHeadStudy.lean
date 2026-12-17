import RCompress.Formats.Brotli.Snapshots.FirstFlags

namespace Experiments.MIHeadStudy

open RCompress Brotli Brotli.Segment Brotli.Snapshots

def run : IO Unit := do
  IO.println "bytes,tests,arrivals,clipped,validDistinct"
  for n in [:33] do
    let mut tests := 0
    let mut clamped := 0
    let mut seen := []
    for k in [:128] do
      let xs := (List.range n).map (fun i => UInt8.ofNat (k*131+i*139+i*i*19))
      for q in [:7] do
        for r in [:6] do
          let p := Snapshots.observe (q,r) xs
          let a := Snapshots.arrival p
          unless a == clip n (q,r) && Snapshots.observe a xs == p do
            throw <| IO.userError "counter"
          if a != (q,r) then clamped := clamped+1
          if k == 0 && q < 4 && r < 3 then seen := a::seen
          tests := tests+1
    unless seen.eraseDups.length == min (n+1) 4*min (n+1) 3 do
      throw <| IO.userError "classes"
    IO.println s!"{n},{tests},42,{clamped},{seen.eraseDups.length}"

end Experiments.MIHeadStudy
