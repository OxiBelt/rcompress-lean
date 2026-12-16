import RCompress.Formats.Zstd.Joint.PendingIndex

namespace RCompress.Zstd.Joined.Pending.Guard
open RCompress.Zstd.Quotient Wire
open RCompress.Zstd.Seq (litBands)

theorem width (k : Nat) : (Band.selected litBands k).width ≤ 16 := by
  have ok : litBands.all (fun b => decide (b.width ≤ 16)) := by decide +kernel
  unfold Band.selected
  cases hit : litBands[Band.find k litBands]? with
  | none => decide
  | some b => exact of_decide_eq_true (List.all_eq_true.mp ok b (List.mem_of_getElem? hit))

theorem update (l k : Nat) : (atCell ll l k).2 ≤ 6 := by
  have ok : ll.all (fun a => a.all (fun b => decide (b.toNat % 8 ≤ 6))) := by decide +kernel
  unfold atCell
  by_cases left : l < ll.size
  · rw [Array.getElem?_eq_getElem left,Option.getD_some]
    by_cases right : k < ll[l].size
    · rw [Array.getElem?_eq_getElem right,Option.getD_some]
      exact of_decide_eq_true (Array.all_eq_true.mp (Array.all_eq_true.mp ok l left) k right)
    · rw [Array.getElem?_eq_none (Nat.le_of_not_gt right)]
      decide
  · rw [Array.getElem?_eq_none (Nat.le_of_not_gt left),Option.getD_none]
    simp

def fee : Late → Nat
  | .raw => 0
  | .pending _ _ _ last => if last then 16 else 22

theorem resolve (s : Late) (p : Nat) : (s.resolve p).2 ≤ fee s := by
  cases s with
  | raw => exact Nat.le_refl _
  | pending l m k last =>
    have := width (k+p)
    have := update l (Band.find (k+p) litBands)
    simp only [Late.resolve,fee]
    split <;> omega

variable {x y : Ledger} {i : Nat}

theorem yes (status : x.state.done = y.state.done)
    (low : x.bits + fee x.state + 2 ≤ y.bits) : Cheaper i x y := by
  refine ⟨status,fun p _ => two ?_⟩
  have := resolve x.state p
  simp only [eval,status]
  omega

theorem no (high : y.bits + fee y.state < x.bits) : ¬ Cheaper i x y := by
  intro h
  have := resolve y.state 0
  have bound := h.initial
  simp only [endCharge,h.1] at bound
  omega

def large (last : Bool) (n : Nat) : Ledger :=
  ⟨.pending 0 1 65536 last,[],n⟩

def cheap (n : Nat) : Ledger := ⟨.pending 0 0 0 true,[],n⟩

/-- The bounds are sharp on arbitrary ledger inputs, even with legal
    length table indices. No reachability of these charges is implied. -/
theorem tight :
    ¬ Cheaper 0 (large false 0) (cheap 23) ∧
    ¬ Cheaper 0 (large true 0) (cheap 17) ∧
    Cheaper 0 (cheap 22) (large false 0) ∧
    Cheaper 0 (cheap 16) (large true 0) := by
  simp only [← test_iff]
  decide +kernel

/-- Avoid prior lookup when the original count and both classes coincide. -/
theorem same (eq : x.state = y.state) : Cheaper i x y ↔ x.bits ≤ y.bits := by
  refine ⟨fun h => ?_,fun h => original eq h i⟩
  have := h.initial
  rw [eq] at this
  omega

def early (x y : Ledger) : Option Bool :=
  if x.state.done ≠ y.state.done then some false
  else if x.state = y.state then some (decide (x.bits ≤ y.bits))
  else if x.bits + fee x.state + 2 ≤ y.bits then some true
  else if y.bits + fee y.state < x.bits then some false
  else none

theorem decided {b : Bool} (h : early x y = some b) :
    b ↔ Cheaper i x y := by
  unfold early at h
  split at h
  next diff =>
    cases h
    simp only [Bool.false_eq_true,false_iff]
    exact fun ok => diff ok.1
  next status =>
    split at h
    next eq =>
      cases h
      rw [decide_eq_true_eq,same eq]
    split at h
    next low =>
      cases h
      exact iff_of_true rfl (yes (by simpa using status) low)
    split at h
    next high =>
      cases h
      exact iff_of_false (by decide) (no high)
    contradiction

end RCompress.Zstd.Joined.Pending.Guard
