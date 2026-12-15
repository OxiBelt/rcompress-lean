import RCompress.Algorithms.Waves.DepthSpectrum

open RCompress RCompress.LZ LZ.Wave

namespace WPeakStudy

def test (r n : Nat) : IO Unit := do
  let full := Profile.profile Profile.depth r (Profile.run n)
  let expected := Peak.spectrum r n
  let h : Bytes := [65,66,67]
  let mixed := (List.range n).map fun i => if i%3 == 0 then Op.byte 66 else .back ((i+1)%3+1)
  let actual := Profile.profile Profile.depth r mixed
  unless full.length == Peak.top r n+1 && actual.length ≤ full.length &&
    expected.all full.contains && full.all expected.contains do
    throw <| IO.userError "capacity"
  for pair in expected do
    let k := pair.2
    let tasks := Peak.use r k (schedule (2^k) n)
    unless Profile.depth.score tasks == pair &&
        perform (Profile.menu r) h mixed tasks == execute h mixed &&
        perform (Profile.menu r) h (Profile.run n) tasks == some (List.replicate n 67) do
      throw <| IO.userError "construction"
    IO.println s!"{n},{r},{full.length},{actual.length},{k},{pair.1}"

end WPeakStudy

def main : IO Unit := do
  IO.println "bytes,max_depth,unit_points,mixed_points,depth,issues"
  for r in [:7] do
    for n in [0,1,2,3,4,7,8,9,15,16,17,22,31,32,33,48,64] do WPeakStudy.test r n
