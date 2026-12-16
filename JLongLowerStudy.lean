import RCompress.Formats.Deflate.Learned.LearnedRunIssues

open RCompress LZ Wave Wave.Direct Deflate Deflate.Learned

structure Summary where
  total : Nat
  least : Nat
  largest : Nat

def schedules (w : Nat) : Nat → Nat → Carry → Summary
  | 0,k,s => if k = 0 then ⟨1,s.issued,s.issued⟩ else ⟨0,1000,0⟩
  | n+1,k,s =>
    if n+1 < 10*k then ⟨0,1000,0⟩ else
    let literal := schedules w n k (Period.token w 1 s (.lit 0))
    if k = 0 then literal else
      let copy := schedules w (n-9) (k-1) (Period.token w 1 s (.copy 1 10))
      ⟨literal.total+copy.total,min literal.least copy.least,max literal.largest copy.largest⟩

def main : IO Unit := do
  IO.println "fresh,copies,tilings,bits,best,worst"
  for f in [false,true] do
    let w := Learned.Run.size f
    let first := if f then Period.token w 1 (start w) (.lit 0) else start w
    for k in [:8] do
      let z := schedules w 70 k first
      unless z.total > 0 && z.least == Learned.Run.work f k && z.largest ≤ w do
        throw <| IO.userError "issues"
      IO.println s!"{f},{k},{z.total},{232-k},{z.least},{z.largest}"
