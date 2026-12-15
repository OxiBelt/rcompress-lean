import RCompress.Formats.Container.TileLinear

open RCompress RCompress.Container Tiles Tiles.Blocks.Restart

namespace TFifoStudy

def group (cap j seed : Nat) (kind : Nat) :=
  let pick := if kind == 0 then false else if kind == 1 then true else
    if kind == 2 then j%2 == 0 else (j*65537+seed*211+j/7)%23 < 13
  if pick then marked cap else blank cap

def test (c d n kind : Nat) : IO Unit := do
  let xs := (List.range n).map fun j => group c j d kind
  let mut fast := Fifo.start
  let mut spec := Queues.start
  let mut old := Search.start
  let mut peak := 0
  let mut reversals := 0
  for g in xs do
    let after := Fifo.step c d fast g
    let q := Queues.step c d spec g
    let direct := Search.push c d old g
    unless Fifo.view after == q && q.best.bits == direct.choice.bits &&
        q.active.length ≤ d do throw <| IO.userError "queue"
    if after.low.rev.length < fast.low.rev.length then reversals := reversals+1
    if after.high.rev.length < fast.high.rev.length then reversals := reversals+1
    peak := max peak q.active.length
    fast := after
    spec := q
    old := direct
  let plan := Search.reconstruct xs fast.best.starts
  unless plan.flatten == xs && fees c d plan == fast.best.bits &&
      plan.all (·.length ≤ d) do throw <| IO.userError "cuts"
  IO.println s!"{c},{d},{n},{kind},{peak},{reversals},{plan.length},{fast.best.bits},{old.choice.starts == fast.best.starts}"

end TFifoStudy

def main : IO Unit := do
  IO.println "cap,depth,blocks,kind,peak,nonempty_reversals,runs,fees,same_plan"
  for c in [4,6,8,12] do
    for d in [1,2,3,4,8,16,31,64,128] do
      for kind in [:4] do TFifoStudy.test c d 257 kind
