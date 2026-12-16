import RCompress.Formats.Deflate.Coupled.WindowFeasibility

namespace RCompress.Deflate.Coupled.Nibble
open RCompress.Deflate.Dynamic LZ Wire PrefixCode

def price (n : Nat) := if n = 0 then 11 else if n ≤ 10 then 12 else 13

theorem pricing (a : Window) : (tier a).bytes = price (residual a) := by
  simp only [tier,price]
  repeat' first | split | rfl | (simp [Tier.bytes];omega)

theorem monotone {x y : Nat} (le : x ≤ y) : price x ≤ price y := by
  unfold price
  repeat' first | omega | split

theorem endpoints_min {xs : Bytes} {a : Window} (ok : Within a xs) :
    min (residual (bounds xs).lo) (residual (bounds xs).hi) ≤ residual a := by
  have h := (feasible xs a).mpr ok
  cases xs with
  | nil =>
    have zero : residual (bounds []).lo = 0 := by decide
    rw [zero]
    omega
  | cons x xs =>
    have near : (bounds (x::xs)).hi.val ≤ (bounds (x::xs)).lo.val + 14 :=
      short_range (x := x) (xs := xs) {}
    unfold Range.admits at h
    unfold residual
    omega

def best (r : Range) : Window :=
  if residual r.lo ≤ residual r.hi then r.lo else r.hi

theorem member {r : Range} (yes : r.lo.val ≤ r.hi.val) : r.admits (best r) := by
  unfold best Range.admits
  split <;> omega

theorem minimum {xs : Bytes} {a : Window} (ok : Within a xs) :
    (tier (best (bounds xs))).bytes ≤ (tier a).bytes := by
  rw [pricing,pricing]
  apply monotone
  have := endpoints_min ok
  unfold best
  split <;> omega

end RCompress.Deflate.Coupled.Nibble
