import RCompress.Formats.Container.TileQueues

open RCompress RCompress.Container Tiles Tiles.Blocks.Restart

namespace TQueueStudy

def test (c d n : Nat) : IO Unit := do
  let mut equal := 0
  let mut same := 0
  let mut peak := 0
  let mut alternatives := 0
  let mut comparisons := 0
  for mask in [:2^n] do
    let gs := (List.range n).map fun i => if mask.testBit i then marked c else blank c
    let q := Queues.run c d gs
    let p := Search.run c d gs
    let plan := Search.reconstruct gs q.best.starts
    unless p.choice.bits == q.best.bits && plan.flatten == gs &&
        fees c d plan == q.best.bits && q.active.length == min d n &&
        q.active.all (fun u => u.value.bits ≥ q.best.bits) do
      throw <| IO.userError "minimum"
    for side in [q.low,q.high] do
      unless (side.zip side.tail).all (fun (u,v) =>
          u.position < v.position && u.value.bits ≤ v.value.bits) do
        throw <| IO.userError "order"
    equal := equal+1
    if p.choice.starts == q.best.starts then same := same+1
    if q.low != [] && q.high != [] then comparisons := comparisons+1
    alternatives := alternatives+(p.candidates.length-1)
    peak := max peak q.active.length
  IO.println s!"{c},{d},{n},{equal},{same},{peak},{alternatives},{comparisons}"

end TQueueStudy

def main : IO Unit := do
  IO.println "cap,depth,blocks,equal_prices,identical_starts,peak,last_scan_tests,last_head_tests"
  for cap in [4,6,8] do
    for d in [1,2,3,4,6,8,16] do
      for n in [:10] do TQueueStudy.test cap d n
