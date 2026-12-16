import RCompress.Formats.Zstd.Reverse.MergeBinding

open RCompress LZ Zstd Backward Backward.Fuse

def strings : Nat → List (List Token)
  | 0 => [[]]
  | n+1 =>
    let tails := strings n
    [Token.lit 7,.copy 1 3,.copy 1 4,.copy 2 5,.copy 3 6].flatMap fun t => tails.map (t::·)

def main : IO Unit := do
  IO.println "n,strings,changed,tokens,after,max_removed"
  for n in [:7] do
    let all := strings n
    let mut changes := 0
    let mut after := 0
    let mut peak := 0
    for ts in all do
      let us := Fuse.fold ts
      unless Fuse.fold us == us && Anchor.normal us && (us == ts) == Anchor.normal ts &&
          Group.pool ts == Group.pool us && ts.length-us.length == Joined.count ts-Joined.count us do
        throw <| IO.userError "fixed point"
      if ts != us then changes := changes+1
      after := after+us.length
      peak := max peak (ts.length-us.length)
    IO.println s!"{n},{all.length},{changes},{all.length*n},{after},{peak}"
