import RCompress.Algorithms.Waves.WaveSeparation

open RCompress RCompress.LZ LZ.Wave
namespace WDepthStudy

def row (d n : Nat) : IO Unit := do
  let xs : List Op := List.replicate n (.back d)
  let h := (List.range d).map (fun i => UInt8.ofNat (i*197+23))
  let actual := materialize h xs (roundsFor n d)
  let baseline := periodic h d n
  let expected := roundsFor n d
  unless actual == some baseline && execute h xs == some baseline do
    throw <| IO.userError "upper bound"
  if expected > 0 then
    unless (materialize h xs (expected-1)).isNone do throw <| IO.userError "lower bound"
  let y := ((List.range 11).find? (fun r => n ≤ 2^r*d)).getD 12
  unless expected == y do throw <| IO.userError "logarithm"
  IO.println s!"{d},{n},{rounds d n},{expected},{2^expected*d},{expected*n}"

end WDepthStudy

def main : IO Unit := do
  IO.println "distance,bytes,direct_waves,stages,covered,dense_lane_updates"
  for d in [1,2,3,4,5,7,8,11,16,17,31,32,64,127,128] do
    let bounds := (List.range 9).flatMap fun r =>
      let n := 2^r*d
      [n-1,n,n+1]
    for n in ([0,1,3,4,7,9,15,17,31,33,64,128,255,256,257,258]++bounds).eraseDups do
      if n ≤ 258 then WDepthStudy.row d n
