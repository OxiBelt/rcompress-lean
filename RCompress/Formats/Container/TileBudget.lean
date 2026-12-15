import RCompress.Formats.Container.TileShift

namespace RCompress.Container.Tiles.Density

/-- Greatest extent at a given bit budget, clipped to the arithmetic domain. -/
def last (w : Nat) :=
  min (2^63-1) (max 3 ((10468093703335306837*w+10889576825030012134)/6557026941221840936))

def admission (n w : Nat) : Prop :=
  n < 4 ∨ 6557026941221840936*n ≤ 10468093703335306837*w+10889576825030012134

instance (n w : Nat) : Decidable (admission n w) := by unfold admission;infer_instance

theorem threshold {n : Nat} (ok : n < 2^63) (w : Nat) : fast n ≤ w ↔ n ≤ last w := by
  unfold fast last
  split <;> omega

theorem products {n : Nat} (ok : n < 2^63) (w : Nat) : admission n w ↔ n ≤ last w := by
  unfold admission last
  omega

theorem admitted (p : Policy) (s : Brotli.Standard) {n : Nat} (ok : Room n) (w : Nat) :
    Sufficient p s n (2^w) ↔ n ≤ last w := by
  rw [minimum_fast p s ok, threshold (by have := ok.cap;omega)]

theorem tight (w : Nat) :
    last w < 2^63 ∧ width (last w) ≤ w ∧ ∀ n, last w < n → n < 2^63 → w < width n := by
  have small : last w < 2^63 := by unfold last;omega
  refine ⟨small,?_,?_⟩
  · rw [formula small,threshold small];exact Nat.le_refl _
  · intro n lt ok
    rw [formula ok]
    exact Nat.lt_of_not_ge fun bad => Nat.not_le_of_lt lt ((threshold ok w).mp bad)

theorem capacity64 : last 64 = 103 ∧ last 128 = 206 := by decide +kernel

end RCompress.Container.Tiles.Density

namespace RCompress.Container.Tiles.Density

def test (x w : BitVec 64) : Option Bool :=
  if x < 9223372036854775808#64 then
    some (decide (x < 4 ∨ wide 6557026941221840936 x ≤
      wide 10468093703335306837 w + 10889576825030012134#128))
  else none

theorem no_wrap (w : BitVec 64) :
    (wide 10468093703335306837 w + 10889576825030012134#128).toNat =
      10468093703335306837*w.toNat + 10889576825030012134 := by
  have := w.isLt
  rw [BitVec.toNat_add,whole]
  apply Nat.mod_eq_of_lt
  change 10468093703335306837*w.toNat+10889576825030012134 < 2^128
  omega

theorem test_eq (x w : BitVec 64) :
    test x w = if x.toNat < 2^63 then some (decide (width x.toNat ≤ w.toNat)) else none := by
  simp only [test,BitVec.lt_def,BitVec.le_def,no_wrap,whole]
  change (if x.toNat < 2^63 then some (decide (admission x.toNat w.toNat)) else none) = _
  split
  next ok =>
    simp only [formula ok,threshold ok,products ok]
  next => rfl

end RCompress.Container.Tiles.Density

namespace RCompress.Container.Tiles.Density.Budget

inductive Policy where
  | direct
  | rhs
  | cutoff
  deriving Repr, BEq, DecidableEq

def admitted (p : Policy) (w : Nat) (xs : List Nat) : List Bool :=
  match p with
  | .direct => xs.map fun n => decide (admission n w)
  | .rhs =>
    let bound := 10468093703335306837*w+10889576825030012134
    xs.map fun n => decide (n < 4 ∨ 6557026941221840936*n ≤ bound)
  | .cutoff =>
    let cap := last w
    xs.map fun n => decide (n ≤ cap)

theorem correct (p : Policy) (w : Nat) (xs : List Nat) (ok : ∀ n ∈ xs, n < 2^63) :
    admitted p w xs = xs.map fun n => decide (width n ≤ w) := by
  cases p <;> apply List.map_congr_left <;> intro n mem
  all_goals
    have good := ok n mem
    simp only [formula good,threshold good]
  · simp only [products good]
  · change decide (admission n w) = _
    simp only [products good]

structure Bill where
  multiplies : Nat
  divides : Nat
  additions : Nat
  wideTests : Nat
  saved : Nat
  deriving Repr, DecidableEq

def bill (w : Policy) (n : Nat) : Bill :=
  match w with
  | .direct => ⟨2*n,0,n,n,0⟩
  | .rhs => ⟨1+n,0,1,n,16⟩
  | .cutoff => ⟨1,1,1,0,8⟩

def Better (x y : Bill) :=
  x.multiplies ≤ y.multiplies ∧ x.divides ≤ y.divides ∧ x.additions ≤ y.additions ∧
    x.wideTests ≤ y.wideTests ∧ x.saved ≤ y.saved ∧ x ≠ y

instance (x y : Bill) : Decidable (Better x y) := by unfold Better;infer_instance

def survives (n : Nat) (p : Policy) :=
  [Policy.direct,.rhs,.cutoff].all fun other => decide (¬Better (bill other n) (bill p n))

theorem frontier (p : Policy) (n : Nat) (active : 0 < n) :
    survives n p = true ↔ p ≠ .rhs ∨ 2 ≤ n := by
  cases p <;> simp [survives,Better,bill] <;> omega

end RCompress.Container.Tiles.Density.Budget
