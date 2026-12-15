import RCompress.Algorithms.Waves.ModeTraffic

open RCompress RCompress.LZ.Wave RCompress.LZ.Wave.Local

namespace WTrafficStudy

def test (r n seed : Nat) : IO Unit := do
  let xs := (List.range n).map fun i =>
    match seed with
    | 0 => Op.back 1
    | 1 => .back 3
    | 2 => .byte 1
    | _ => .back ((i*23+seed*5)%16+1)
  let w := 2^r
  let d := r-1
  let mut bank := Bank.init w 0 d
  let mut reads := 0
  for (x,i) in xs.zipIdx do
    let (values,more) := Bank.feed (raw w (min (w-1) i) x) bank
    for (v,j) in (values.take d).zipIdx do
      if uses w j v then reads := reads+1
    bank := more
  let bound := Traffic.maximum n w d
  unless reads ≤ bound && bound ≤ n*d && (seed != 0 || reads == bound) do
    throw <| IO.userError "lookup bound"
  let ms := Mode.mk 0 0 :: Profile.menu r
  let fee : Fee := (·.stages)
  let proposals := n * ms.countP Traffic.positive
  if n ≤ 16 then
    unless reads == Traffic.queries xs w d && Traffic.allTrials ms fee xs == proposals do
      throw <| IO.userError "reference"
  let prices := weighted ms fee xs
  unless prices.size == n+1 do throw <| IO.userError "table length"
  IO.println s!"{w},{n},{seed},{d},{reads},{bound},{proposals},{decide (n ≤ 16)}"

end WTrafficStudy

def main : IO Unit := do
  IO.println "width,length,pattern,history_levels,lookups,worst,extensions,reference_checked"
  for r in [:8] do
    for n in [0,1,3,5,9,15,16,31,64,127,259,1024,4096] do
      for i in [:4] do WTrafficStudy.test r n i
