import RCompress.Algorithms.Waves.ProbeAdversary

open RCompress.LZ.Wave.Joint.Probe

def adaptive (n count : Nat) : Tree n :=
  let qs := edges n
  let probe := qs.take count
  Tree.collect probe fun hints =>
    if quiet hints then
      Tree.collect (qs.drop count) fun fees =>
        if quiet fees then .done fun _ => false
        else .ask none fun ready => .done fun i => ready && fees (some i)
    else
      .ask none fun ready =>
        if ready then Tree.collect (qs.drop count ++ probe) fun fees =>
          .done fun i => fees (some i)
        else .done fun _ => false

def main : IO Unit := do
  IO.println "edges,prefetched,header,fee,lower,challenge_peak,all_peak"
  for n in [1:8] do
    for i in [:n+1] do
      let t := adaptive n i
      let cube := (List.range (2^(n+1))).map (bits n)
      unless cube.all (fun x => (List.finRange n).all fun j => t.run x j == output x j) do
        throw <| IO.userError "exact"
      for (h,a) in [(1,1),(3,1),(7,2),(13,1)] do
        let score (x : Input n) := loss h a x (t.path x)
        let one := ((none :: edges n).map (fun j => score (lone j))).foldl max 0
        let all := (cube.map score).foldl max 0
        unless min h (n*a) ≤ one && one ≤ all do throw <| IO.userError "witness"
        IO.println s!"{n},{i},{h},{a},{min h (n*a)},{one},{all}"
