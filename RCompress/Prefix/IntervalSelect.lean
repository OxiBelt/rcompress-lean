import RCompress.Prefix.PackedCounts

namespace RCompress.PrefixCode.Threshold.Cache
open Enumerate

/-- Search a closed index interval. Carry the lower cumulative count
    so the residual ordinal is available without an extra probe. -/
def search (f : Nat → Nat) (i lo hi start : Nat) : Nat → Nat × Nat
  | 0 => (lo,i-start)
  | fuel+1 =>
    if hi ≤ lo then (lo,i-start) else
    let mid := (lo+hi+1)/2
    let price := f mid
    if price ≤ i then search f i mid hi price fuel
    else search f i lo (mid-1) start fuel

theorem search_eq {f : Nat → Nat} {i lo hi j fuel : Nat}
    (low : lo ≤ j) (high : j ≤ hi) (room : hi-lo < 2^fuel)
    (cut : ∀ x, lo ≤ x → x ≤ hi → (f x ≤ i ↔ x ≤ j)) :
    search f i lo hi (f lo) fuel = (j,i-f j) := by
  induction fuel generalizing lo hi with
  | zero =>
    have eq : lo = j := by rw [Nat.pow_zero] at room; omega
    rw [search,eq]
  | succ fuel ih =>
    rw [search]
    split
    next => rw [show lo = j by omega]
    next =>
      rw [Nat.pow_succ] at room
      dsimp only
      split
      next left =>
        have le := (cut ((lo+hi+1)/2) (by omega) (by omega)).mp left
        exact ih le high (by omega) (fun x a b => cut x (by omega) b)
      next right =>
        have more : ¬ (lo+hi+1)/2 ≤ j :=
          fun e => right ((cut _ (by omega) (by omega)).mpr e)
        exact ih low (by omega) (by omega) (fun x a b => cut x a (by omega))

variable {n r p b i : Nat}

def pick (t : Cache) (r p b i : Nat) :=
  search (before t r b) i 0 (min b (2*p)) 0 8

theorem interval (cap : n ≤ 10) (level : r < n) (budget : b ≤ 254)
    (valid : i < count (r+1) p b) :
    let f := fun a => count r a (b-a)
    let j := select f (min b (2*p)+1) i
    pick (build n) r p b i = (j,i-prefixSum f j) := by
  rw [count] at valid
  obtain ⟨limit,lo,hi⟩ := located valid
  let f := fun a => count r a (b-a)
  let j := select f (min b (2*p)+1) i
  change j < min b (2*p)+1 at limit
  change prefixSum f j ≤ i at lo
  change i < prefixSum f j + f j at hi
  have jcap : j ≤ min b (2*p) := by omega
  have cut (x : Nat) (_ : 0 ≤ x) (le : x ≤ min b (2*p)) :
      before (build n) r b x ≤ i ↔ x ≤ j := by
    rw [prefix_eq cap level budget (by omega)]
    change prefixSum f x ≤ i ↔ _
    constructor
    · intro yes
      by_cases eq : x ≤ j
      · exact eq
      have := monotone (f := f) (i := j+1) (j := x) (by omega)
      rw [prefixSum] at this
      omega
    · intro small
      exact Nat.le_trans (monotone small) lo
  have eh := search_eq (Nat.zero_le _) jcap (by omega : min b (2*p) - 0 < 2^8) cut
  rw [prefix_eq cap level budget (show j ≤ b+1 by omega)] at eh
  exact eh

end RCompress.PrefixCode.Threshold.Cache
