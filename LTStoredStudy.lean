import RCompress.Formats.Brotli.Scalars.FixedCheckpoint

open RCompress Brotli Brotli.Scalars

def main : IO Unit := do
  IO.println "class,prefixes,distinct,suffixes,accepted,changed"
  let cuts := [0,1,2,130,2178,67714]
  let mut seen := Array.replicate 67714 false
  for k in [:5] do
    let l := cuts[k]!
    let r := cuts[k+1]!
    let mut accepted := 0
    let mut changed := 0
    for i in [l:r] do
      let c : Mask.Code := ⟨i%67714,Nat.mod_lt _ (by decide)⟩
      let a := Mask.unpack c
      let h := Mask.state a.input a.target
      unless h == c && !seen[h.val]! do throw <| IO.userError "code"
      seen := seen.setIfInBounds h.val true
      for p in [a.first,32768] do
        let pick := Mask.only p
        let u := pick.before
        let v := pick.after
        let q := Mask.scan true (Mask.unpack h) u v
        unless q == Mask.scan true .any (a.input++u) (a.target++v) &&
            Mask.answer h u v == decide (a.Allows p) do throw <| IO.userError "checkpoint"
        if q != .reject then accepted := accepted+1
        if q != a then changed := changed+1
    IO.println s!"{k},{r-l},{r-l},{2*(r-l)},{accepted},{changed}"
