import RCompress.Algorithms.Waves.PeriodicRemap

open RCompress RCompress.LZ LZ.Wave
namespace WRemapStudy

def run (d cap : Nat) : IO Unit := do
  let h := (List.range d).map (fun i => UInt8.ofNat (i*79+11))
  let mut steps := 0
  let mut changed := 0
  let mut far := 0
  let mut candidates := 0
  for n in [0,1,2,3,4,7,8,13,16,31,32,61,128,258] do
    let ys := Shortcut.copy cap d n
    unless execute h ys == some (periodic h d n) do throw <| IO.userError "period"
    for j in [:n] do
      let r := Shortcut.offset cap d j
      unless d ≤ r && r ≤ max cap d && r%d == 0 && r-d ≤ j do
        throw <| IO.userError "budget"
      let last := ((List.range (j/d+1)).filter (fun q => (q+1)*d ≤ max cap d)).getLastD 0
      unless r == (last+1)*d do throw <| IO.userError "furthest"
      steps := steps+1
      if d < r then changed := changed+1
      far := max far r
      candidates := candidates+j/d+1
  IO.println s!"{d},{cap},{steps},{changed},{far},{candidates}"

end WRemapStudy

def main : IO Unit := do
  IO.println "distance,cap,ops,shortcuts,farthest,ordinal_candidates"
  for d in [1:33] do
    for cap in [0,1,2,3,5,7,8,15,16,31,32,64,256] do WRemapStudy.run d cap
