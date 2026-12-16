import RCompress.Algorithms.Waves.ProbeLast

open RCompress.LZ.Wave.Joint.Probe

def words : Nat → List (List Nat)
  | 0 => [[]]
  | n+1 => (words n).flatMap fun xs => (List.range 4).map (·::xs)

def main : IO Unit := do
  IO.println "length,paths,last_is_repeat,distinct_keys"
  for n in [1:9] do
    let paths := words n
    let mut repeats := 0
    let mut keys := 0
    for xs in paths do
      let uniq := xs.eraseDups
      let j := uniq.getLast?.getD 4
      let before := xs.takeWhile (· != j)
      unless xs[before.length]? == some j && !before.contains j &&
          xs.all (fun i => i == j || before.contains i) do
        throw <| IO.userError "last-new"
      keys := keys+uniq.length
      if (xs.take (n-1)).contains (xs.getLast?.getD 4) then repeats := repeats+1
    IO.println s!"{n},{paths.length},{repeats},{keys}"
