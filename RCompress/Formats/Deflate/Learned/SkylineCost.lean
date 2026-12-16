import RCompress.Formats.Deflate.Learned.SkylineNetwork
import RCompress.Formats.Deflate.Learned.LearnedEnvelope

namespace RCompress.Deflate.Learned.Skyline.Network
open RCompress.Deflate.Dynamic

/-- Paired min/max counts as two comparisons at a single abstract stage.
    Charge both predicate comparisons irrespective of short circuit. -/
structure Cost where
  work : Nat
  span : Nat
  deriving BEq, Repr

def bill : Nat → List (Option Nat) → Cost
  | 0,xs => if (xs.headD none).isSome then ⟨4,3⟩ else ⟨0,3⟩
  | k+1,xs =>
    let a := bill k (xs.take (2^k))
    let b := bill k (xs.drop (2^k))
    ⟨a.work+b.work+4,max a.span b.span+2⟩

def cost (x : List (Option Nat)) (k : Nat) :=
  Cost.mk (4*(2^k-1)+4*(x.filterMap id).length) (3+2*k)

theorem counted {k : Nat} {x : List (Option Nat)} (fit : x.length ≤ 2^k) :
    bill k x = cost x k := by
  induction k generalizing x with
  | zero =>
    cases x with
    | nil => rfl
    | cons v vs =>
      have no : vs = [] := by
        rw [List.length_cons] at fit
        exact List.length_eq_zero_iff.mp (by omega)
      subst vs
      cases v <;> rfl
  | succ k ih =>
    have pos := Nat.two_pow_pos k
    rw [Nat.pow_succ] at fit
    have sizes := congrArg (fun zs => (zs.filterMap id).length)
      (List.take_append_drop (2^k) x)
    simp only [List.filterMap_append,List.length_append] at sizes
    rw [bill]
    simp only [ih (x := x.take (2^k)) (by rw [List.length_take];omega),
      ih (x := x.drop (2^k)) (by rw [List.length_drop];omega),cost,Nat.pow_succ]
    congr 1 <;> omega

theorem fixed (b : Books) (w : Nat) (ds : List Nat) :
    let q := Bank.build b w ds
    bill 5 q.toList = ⟨124+4*(Bank.compact q).length,13⟩ ∧
      (bill 5 q.toList).work ≤ 232 := by
  have fit := size b w ds
  have limit := Bank.size (Bank.result b w ds)
  have cap : slots w ≤ 27 := Nat.min_le_left ..
  simp only [counted fit,cost]
  change _ = _ ∧ 124+4*(Bank.compact _).length ≤ 232
  exact ⟨rfl,by omega⟩

end RCompress.Deflate.Learned.Skyline.Network
