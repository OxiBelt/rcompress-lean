import RCompress.Formats.Zstd.Reverse.PriceReverse

open RCompress LZ Zstd Backward Backward.Deferred

def traces : Nat → List (List Token)
  | 0 => [[]]
  | k+1 =>
    let tails := traces k
    [Token.lit 0,.copy 1 3,.copy 2 3,.copy 4 4,.copy 61 3,.copy 62 3].flatMap fun t =>
      tails.map (t::·)

def main : IO Unit := do
  IO.println "length,traces,old_states,new_states,resolved,price_tests"
  for n in [:7] do
    let cases := traces n
    let mut before : Std.HashSet Nat := ∅
    let mut after : Std.HashSet Nat := ∅
    let mut paid := 0
    let mut tests := 0
    for ts in cases do
      let (p,fee) := Reduce.run ts
      let full := Pattern.scan ts
      before := before.insert (code 62 full)
      after := after.insert (Reduce.address 62 p)
      unless decide (Reduce.Canonical p) && Reduce.read 62 (Reduce.address 62 p) == p do
        throw <| IO.userError "state"
      paid := paid+fee
      for r in [initial,⟨61,62,2⟩,⟨2,2,4⟩] do
        for l in [0,1] do
          unless fee+due p.book r l == Seq.offsetPrice (Anchor.predict r (asks l ts)) do
            throw <| IO.userError "charge"
          tests := tests+1
    IO.println s!"{n},{cases.length},{before.size},{after.size},{paid},{tests}"
