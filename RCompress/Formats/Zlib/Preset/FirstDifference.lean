import RCompress.Formats.Zlib.Preset.PresetSeparation

namespace RCompress.Zlib.Preset
open Wire LZ

/-- Count consecutive equal observations out to a cap. If both histories
    end together, every remaining position is also indistinguishable. -/
def common : Nat → Bytes → Bytes → Nat
  | 0,_,_ => 0
  | n+1,[],[] => n+1
  | n+1,x::xs,y::ys => if x = y then common n xs ys + 1 else 0
  | _+1,_,_ => 0

theorem commonBound (n : Nat) (x y : Bytes) : common n x y ≤ n := by
  induction n generalizing x y with
  | zero => simp [common]
  | succ n ih =>
    cases x <;> cases y <;> simp [common]
    split <;> simp [ih]

theorem prefixEq {v n : Nat} (small : v ≤ n) (x y : Bytes) :
    v ≤ common n x y ↔ x.take v = y.take v := by
  induction n generalizing v x y with
  | zero =>
    have eq : v = 0 := by omega
    simp [eq]
  | succ n ih =>
    cases v with
    | zero => simp
    | succ v =>
      cases x with
      | nil => cases y <;> simp [common] <;> omega
      | cons x xs =>
        cases y with
        | nil => simp [common]
        | cons y ys =>
          by_cases eq : x = y
          · simp [common,eq,ih (by omega : v ≤ n)]
          · simp [common,eq]

def shared (cap : Nat) (d e : Bytes) :=
  common cap (retain cap d).reverse (retain cap e).reverse

theorem through {w cap : Nat} (le : w ≤ cap) (d e : Bytes) :
    w ≤ shared cap d e ↔ retain w d = retain w e := by
  rw [shared,prefixEq le,List.take_reverse,List.take_reverse,List.reverse_inj]
  change retain w (retain cap d) = retain w (retain cap e) ↔ _
  rw [Credit.shrink le,Credit.shrink le]

theorem divergence (cap : Nat) (d e : Bytes) :
    let k := shared cap d e
    k ≤ cap ∧ (∀ i, i < k → slot d i = slot e i) ∧
    (k < cap → slot d k ≠ slot e k) := by
  let k := shared cap d e
  have le : k ≤ cap := commonBound ..
  have before := (visible ..).mp ((through le d e).mp (Nat.le_refl _))
  refine ⟨le,before,?_⟩
  intro lt eq
  have ok : retain (k+1) d = retain (k+1) e := by
    apply (visible ..).mpr
    intro i h
    rcases Nat.eq_or_lt_of_le (by omega : i ≤ k) with rfl|earlier
    · exact eq
    · exact before i earlier
  have high : k+1 ≤ k := (through lt d e).mpr ok
  omega

end RCompress.Zlib.Preset
