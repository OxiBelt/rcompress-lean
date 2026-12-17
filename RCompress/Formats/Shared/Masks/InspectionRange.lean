import RCompress.Formats.Shared.Masks.InspectionBill

namespace RCompress.Shared.Masks
open Brotli Brotli.Segment Brotli.Segment.Tile

namespace Inspect

def low (l : Library) (i : Nat) := min 1 (l.group i).size
def high (l : Library) (i : Nat) := (l.group i).size

theorem interval (l : Library) (i : Nat) :
    low l i ≤ tests l i ∧ tests l i ≤ high l i := by
  refine ⟨?_,(value l i).2⟩
  unfold low tests
  rw [← Array.length_toList]
  cases (l.group i).toList with
  | nil => exact Nat.le_refl _
  | cons t ts =>
    cases h : fullWord t <;> simp only [run,h,↓reduceIte,List.length_cons,Bool.false_eq_true]
      <;> omega

theorem mono {a b : Nat → Nat} (h : ∀ i, a i ≤ b i) (keys : List Nat) :
    saved a keys ≤ saved b keys := by
  induction keys with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    have := h x
    by_cases mem : x ∈ xs <;> simp only [saved,mem,↓reduceIte] <;> omega

def marks (l : Library) (bs : List Binding) := capacities l.arity (touched l bs)

def forecast (l : Library) (bs : List Binding) (used : Array Nat) (fee : Nat → Nat) :=
  let own := (bs.map (fun b => fee (l.index b))).sum
  let grouped := ((List.range l.arity).map (fun i =>
    if 0 < used[i]?.getD 0 then fee i else 0)).sum
  own-grouped

theorem forecastEq (l : Library) (bs : List Binding) (fee : Nat → Nat) :
    forecast l bs (marks l bs) fee = saved fee (bs.map l.index) := by
  have eq : ((List.range l.arity).map (fun i =>
      if 0 < (marks l bs)[i]?.getD 0 then fee i else 0)).sum =
      paid fee (bs.map l.index) l.arity := by
    apply congrArg (List.sum (α := Nat))
    apply List.map_congr_left
    intro i h
    simp only [marks,cap _ (List.mem_range.mp h),Option.getD_some,invoked]
  have ok : ∀ x ∈ bs.map l.index, x < l.arity := by
    intro x hit
    obtain ⟨b,_,rfl⟩ := List.mem_map.mp hit
    exact l.fits b
  have balance := exactCount fee _ _ ok
  simp only [List.map_map,Function.comp_def] at balance
  simp only [forecast,eq]
  omega

theorem bounds (l : Library) (bs : List Binding) :
    let used := marks l bs
    let actual := saved (tests l) (bs.map l.index)
    forecast l bs used (low l) ≤ actual ∧ actual ≤ forecast l bs used (high l) := by
  simp only [forecastEq]
  exact ⟨mono (fun i => (interval l i).1) _,mono (fun i => (interval l i).2) _⟩
end Inspect

end RCompress.Shared.Masks
