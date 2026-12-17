import RCompress.Formats.Brotli.Snapshots.Intervals

namespace RCompress.Brotli.Snapshots
open Segment Segment.Lane

namespace Ordinal

/-- Select the last interval without reading its weight. The residual
    index may be too large. Its consumer must check its own domain. -/
def defer (w : Weight) : List State → Nat → Option (State × Nat) × Nat
  | [], _ => (none,0)
  | r::rs, i =>
    if rs = [] then (some (r,i),0)
    else
      let cap := w r
      if i < cap then (some (r,i),1)
      else let z := defer w rs (i-cap); (z.1,z.2+1)

def inspections (w : Weight) : List State → Nat → Nat
  | [], _ => 0
  | r::rs, i =>
    if i < w r then 1 else inspections w rs (i-w r)+1

theorem saving (w : Weight) (rs : List State) (i : Nat) :
    (defer w rs i).2 ≤ rs.length-1 ∧
    (defer w rs i).2 = min (inspections w rs i) (rs.length-1) := by
  induction rs generalizing i with
  | nil => simp [defer,inspections]
  | cons r rs ih =>
    rw [defer,inspections,List.length_cons]
    by_cases empty : rs = []
    · subst rs;simp
    · have positive := List.length_pos_iff.mpr empty
      have small := ih (i-w r)
      rw [ite_eq_right empty]
      dsimp only
      split <;> omega

theorem continueEq {α : Type} (w : Weight) (rs : List State) (i : Nat)
    (f : State × Nat → Option α)
    (reject : ∀ r ∈ rs, ∀ j, w r ≤ j → f (r,j) = none) :
    (defer w rs i).1.bind f = (locate w rs i).bind f := by
  induction rs generalizing i with
  | nil => rfl
  | cons r rs ih =>
    rw [defer,locate]
    by_cases empty : rs = []
    · subst rs
      simp only [↓reduceIte,Option.bind_some]
      split
      · rfl
      next no => exact reject r List.mem_cons_self i (Nat.le_of_not_gt no)
    · rw [ite_eq_right empty]
      dsimp only
      split
      · rfl
      · exact ih _ (fun x h => reject x (List.mem_cons_of_mem r h))

theorem guardNecessary :
    (defer (fun _ => 1) [(0,0)] 1).1 = some ((0,0),1) ∧
    locate (fun _ => 1) [(0,0)] 1 = none := by decide +kernel

end Ordinal

end RCompress.Brotli.Snapshots
