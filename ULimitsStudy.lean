import RCompress.Formats.Zstd.Reverse.DeferredSharp

open RCompress LZ Zstd Backward Backward.Deferred

def words : Nat → List (List Token)
  | 0 => [[]]
  | n+1 =>
    let old := words n
    [Token.lit 0,.copy 1 3,.copy 2 3,.copy 3 3].flatMap fun t => old.map (t::·)

def main : IO Unit := do
  IO.println "length,words,work,peak,formula,ties"
  for n in [:9] do
    let paths := words n
    let loads := paths.map Deferred.work
    let peak := loads.max?.getD 0
    unless peak == limit n do throw <| IO.userError "peak"
    IO.println s!"{n},{paths.length},{loads.sum},{peak},{limit n},{loads.count peak}"
