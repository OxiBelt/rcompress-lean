import RCompress.Formats.Zstd.Reverse.DeferredFold

open RCompress LZ Zstd Backward Backward.Deferred

def paths : Nat → List (List Token)
  | 0 => [[]]
  | n+1 =>
    let tail := paths n
    [Token.lit 0,.copy 1 3,.copy 2 4,.copy 3 5,.copy 4 6].flatMap fun x => tail.map (x::·)

def main : IO Unit := do
  IO.println "n,paths,records,triples,charges"
  for n in [:7] do
    let all := paths n
    let mut states := []
    let mut triples := 0
    for ts in all do
      let p := Pattern.scan ts
      unless p.book == Deferred.pending ts && Pattern.read (Deferred.pending ts) == p &&
          decide p.Valid do throw <| IO.userError "pattern"
      if p.book.length == 3 then triples := triples+1
      for r in [initial,⟨4,4,4⟩] do
        unless Pattern.price ts r 0 == Deferred.finish r 0 ts do throw <| IO.userError "cost"
      states := p::states
    IO.println s!"{n},{all.length},{states.eraseDups.length},{triples},{2*all.length}"
