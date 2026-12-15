import RCompress.Algorithms.Waves.SetupEnvelope

open RCompress LZ LZ.Wave Shortcut.Bands Setup

namespace WRobStudy

def masks : Nat → List (List Bool)
  | 0 => [[]]
  | n+1 => (masks n).flatMap fun xs => [false::xs,true::xs]

def test (id : Nat) (ts : List Token) (cap : Nat) : IO Unit := do
  let js := jobs 1 cap ts
  let mut checked := 0
  let mut observations := 0
  let mut middle := 0
  let mut strict := 0
  let mut offset := 0
  for (a,b) in [(0,0),(0,3),(1,5),(2,9),(4,12),(7,19)] do
    let mut localBest := 2^30
    for fs in masks js.length do
      let code := Setup.bind ts fs
      let bound := worst js a b fs
      let mut actual := 0
      for rate in [a:b+1] do
        let paid := (code.map (quoted ⟨1,rate⟩ cap)).sum
        let optimum := total ⟨1,rate⟩ cap ts
        unless cost js rate fs == paid && optimum ≤ paid do throw <| IO.userError "pricing"
        actual := max actual (paid-optimum)
        observations := observations+1
      unless actual == bound do throw <| IO.userError "extrema"
      localBest := min localBest actual
      checked := checked+1
    let estimate := worst js a b (adapt js ((a+b)/2))
    if localBest < estimate then strict := strict+1
    offset := offset+localBest
    middle := middle+estimate
  IO.println s!"{id},{cap},{js.length},{checked},{observations},{offset},{middle},{strict}"

end WRobStudy

def main : IO Unit := do
  IO.println "case,cap,jobs,assignments,rate_checks,minimax_sum,midpoint_sum,strict_cases"
  let data : List (List Token) :=
    [[],[.lit 1],[.copy 3 3,.copy 3 3],[.copy 1 5,.copy 3 17,.copy 5 11],
      [.lit 3,.copy 2 3,.copy 4 19,.copy 1 3,.copy 1 21,.copy 5 44],
      List.replicate 7 (.copy 3 3)]
  for (ts,id) in data.zipIdx do
    for c in [5,6,7,9,12,24,48] do WRobStudy.test id ts c
