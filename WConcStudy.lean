import RCompress.Algorithms.Waves.StagePotential

open RCompress RCompress.LZ.Wave.Uniform

namespace WConcStudy

def allocations (r : Nat) : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 =>
    let tail := allocations r n
    (List.range (r+1)).flatMap fun d => tail.map (d::·)

def check (r m : Nat) : IO Unit := do
  let all := allocations r m
  let mut wins := 0
  let mut peak := 0
  for s in [:m*r+1] do
    let ds := fill r s m
    let group := all.filter (fun a => a.sum == s)
    let best := ((group.map slots).max?).getD 0
    let low := ((group.map slots).min?).getD 0
    unless ds.sum == s && ds.length == m && ds.all (· ≤ r) && slots ds == best &&
        best == m+bonus r s do throw <| IO.userError "exchange"
    if low < best then wins := wins+1
    peak := max peak (best-low)
  IO.println s!"{r},{m},{all.length},{m*r+1},{wins},{peak}"

end WConcStudy

def main : IO Unit := do
  IO.println "max_depth,issues,allocations,budgets,strict_range,max_spread"
  for r in [:6] do
    for m in [:7] do WConcStudy.check r m
