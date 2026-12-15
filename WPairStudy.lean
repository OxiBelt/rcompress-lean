import RCompress.Algorithms.Waves.SetupPareto

open RCompress LZ LZ.Wave Shortcut.Bands.Setup

namespace WPairStudy

def all (lo hi : Nat) : List Job → List (Nat × Nat)
  | [] => [(0,0)]
  | j::js => (all lo hi js).flatMap fun x => [false,true].map fun r =>
    (fee j lo r-ideal j lo+x.1,fee j hi r-ideal j hi+x.2)

def check (lo hi : Nat) (js : List Job) : IO Unit := do
  let full := (all lo hi js).eraseDups
  let best := full.filter fun x =>
    !full.any fun y => x != y && y.1 ≤ x.1 && y.2 ≤ x.2
  let found := points js lo hi
  let cap := min (loss js lo (adapt js hi)) (loss js hi (adapt js lo))+1
  unless found.length == best.length && best.all found.contains && found.length ≤ cap do
    throw <| IO.userError "frontier"
  for x in solve lo hi js do
    unless x.flags.length == js.length && x.first == loss js lo x.flags &&
      x.last == loss js hi x.flags do throw <| IO.userError "witness"

def test (kind n : Nat) : IO Unit := do
  let js := (List.range n).map fun i =>
    match kind with
    | 0 => Job.mk 2 1
    | 1 => Job.mk (2*2^i) (2^i)
    | 2 => Job.mk ((i+1)*3) (i+2)
    | _ => Job.mk ((19*i+5)%41+1) ((17*i+3)%19+1)
  check 1 3 js
  let rows := solve 1 3 js
  let cap := min (loss js 1 (adapt js 3)) (loss js 3 (adapt js 1))+1
  let work := match js with
    | [] => 0
    | j::tail => order.cost (step j 1 3 (solve 1 3 tail))
  IO.println s!"{kind},{n},{2^n},{rows.length},{cap},{work}"

end WPairStudy

def main : IO Unit := do
  IO.println "case,jobs,masks,points,price_bound,last_prune_comparisons"
  for kind in [:4] do
    for n in [:9] do WPairStudy.test kind n
