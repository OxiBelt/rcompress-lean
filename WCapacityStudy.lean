import RCompress.Algorithms.Waves.WaveCapacity

open RCompress RCompress.LZ LZ.Wave LZ.Wave.Profile
namespace WCapacityStudy

def test (r n pattern : Nat) : IO Unit := do
  let h := (List.range 64).map UInt8.ofNat
  let xs := (List.range n).map fun i =>
    match pattern with
    | 0 => Op.back 1
    | 1 => Op.back 2
    | 2 => Op.byte (UInt8.ofNat i)
    | _ => Op.back ((i*5+1)%9+1)
  let some v := execute h xs | throw <| IO.userError "source"
  let p := blocks r n
  let result := perform (menu r) h xs p
  let f := profile total r xs
  let g := profile depth r xs
  let bound := budget r n
  unless result == some v && total.score p == (rounds (2^r) n,bound) &&
      f.length ≤ bound+1 && f.all (fun x => x.2 ≤ bound) && g.length ≤ r+1 do
    throw <| IO.userError "capacity"
  if pattern == 0 then
    unless f.length == bound+1 && g.length == 1+min r (roundsFor n 1) do
      throw <| IO.userError "possible gap"
  IO.println s!"{r},{n},{pattern},{p.length},{bound},{f.length},{g.length}"

end WCapacityStudy

def main : IO Unit := do
  IO.println "exponent,bytes,pattern,fewest_issues,stage_limit,total_points,peak_points"
  for r in [:6] do
    for n in [0,1,2,3,4,7,8,9,15,16,17,23,31,32,33,47,64] do
      for pat in [:4] do WCapacityStudy.test r n pat
