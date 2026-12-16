import RCompress.Formats.Deflate.Coupled.WindowPortfolio

namespace RCompress.Deflate.Coupled.Nibble
open RCompress.Deflate.Dynamic LZ Wire PrefixCode

theorem compareCost (s : Summary) (tie : Bool) (u v : Program) :
    (compareAt s tie u v).price s = min (u.price s) (v.price s) := by
  unfold compareAt
  split <;> omega

theorem shortest {xs : Bytes} {p : Program} (ok : p.admitted xs) (tie : Bool) :
    (write xs tie).length ≤ (p.writes xs).length := by
  let s := measure xs
  let first := compareAt s tie .stored .fixedOnly
  have cost : first.price s = min (Program.stored.price s) (Program.fixedOnly.price s) :=
    compareCost ..
  have eq : chooseFrom s.windows = choose xs := by simp [s,measure_eq,choose]
  rw [write,← priced,← priced]
  change (decideAt s tie).price s ≤ p.price s
  rw [show decideAt s tie = (match choose xs with
      | none => first | some a => compareAt s tie first (.packed a)) from by
    simp only [decideAt,eq,first];cases choose xs <;> rfl]
  cases h : choose xs with
  | none =>
    change first.price s ≤ _
    cases p with
    | stored | fixedOnly => omega
    | packed b => exact (skip.mp h ⟨b,ok⟩).elim
  | some a =>
    change (compareAt s tie first (.packed a)).price s ≤ _
    rw [compareCost]
    cases p with
    | stored | fixedOnly => omega
    | packed b =>
      apply Nat.le_trans (Nat.min_le_right ..)
      unfold s
      rw [priced,priced]
      simpa only [Program.writes,Array.length_toList] using (chosen h).2 b ok

theorem tieSize (xs : Bytes) : (write xs false).length = (write xs true).length :=
  Nat.le_antisymm (shortest (selected xs true) false) (shortest (selected xs false) true)

theorem byteCap (xs : Bytes) (tie : Bool) :
    (write xs tie).length ≤ xs.length+5*max 1 ((xs.length+65534)/65535) ∧
    (write xs tie).length ≤ fixedBytes xs ∧
    (∀ a, Within a xs → (write xs tie).length ≤ (tier a).bytes+xs.length/2+1) := by
  rw [← Deflate.store_size,← fixedLen]
  refine ⟨shortest (p := .stored) (by trivial) tie,
    shortest (p := .fixedOnly) (by trivial) tie,?_⟩
  intro a ok
  have h := shortest (p := .packed a) (xs := xs) ok tie
  simpa only [Program.writes,Array.length_toList,(allocation a xs).1] using h

end RCompress.Deflate.Coupled.Nibble
