import RCompress.Formats.Brotli.Transforms

namespace RCompress.Shared.Search
open Brotli

/-- A bound test lets an implementation return only the least address
    while the specification still ranges over every occurrence. -/
def Under (x : Option Nat) (k : Nat) := ∃ r, x = some r ∧ r ≤ k
def Minimum (x : Option Nat) (P : Nat → Prop) :=
  ∀ k, Under x k ↔ ∃ i, P i ∧ i ≤ k

def cheaper : Option Nat → Option Nat → Option Nat
  | none,b => b
  | a,none => a
  | some i,some j => some (min i j)

def reduce {α : Type} (xs : List α) (f : α → Option Nat) :=
  xs.foldl (fun a x => cheaper a (f x)) none

variable {x y : Option Nat} {i k : Nat} {P : Nat → Prop}

@[simp] theorem no : ¬ Under none k := by simp [Under]
@[simp] theorem yes : Under (some i) k ↔ i ≤ k := by simp [Under]

theorem equal (h : ∀ k, Under x k ↔ Under y k) : x = y := by
  cases x with
  | none => cases y with
    | none => rfl
    | some n => simpa using h n
  | some n =>
    have step := (h n).mp (yes.mpr (Nat.le_refl _))
    obtain ⟨j,rfl,le⟩ := step
    have : n ≤ j := yes.mp ((h j).mpr (yes.mpr (Nat.le_refl _)))
    rw [Nat.le_antisymm this le]

theorem Minimum.exact (h : Minimum x P) (found : x = some i) :
    P i ∧ ∀ j, P j → i ≤ j := by
  subst x
  have best : ∀ j, P j → i ≤ j :=
    fun j ok => yes.mp ((h j).mpr ⟨j,ok,Nat.le_refl _⟩)
  obtain ⟨j,hj,le⟩ := (h i).mp (yes.mpr (Nat.le_refl _))
  exact ⟨(Nat.le_antisymm (best j hj) le).symm ▸ hj,best⟩

theorem Minimum.absent (h : Minimum x P) : x = none ↔ ¬ ∃ i, P i := by
  constructor
  · rintro rfl ⟨j,p⟩
    exact no ((h j).mpr ⟨_,p,Nat.le_refl _⟩)
  · intro neg
    cases x with
    | none => rfl
    | some a => exact (neg ⟨_,(h.exact rfl).1⟩).elim

theorem Minimum.same (h : Minimum x P) (g : Minimum y P) : x = y :=
  equal (fun k => (h k).trans (g k).symm)

theorem lift (h : Minimum x P) (f : Nat → Nat) (mono : ∀ i j, i ≤ j → f i ≤ f j) :
    Under (x.map f) k ↔ ∃ i, P i ∧ f i ≤ k := by
  cases x with
  | none => exact iff_of_false no (fun ⟨_,p,_⟩ => h.absent.mp rfl ⟨_,p⟩)
  | some i =>
    have m := h.exact rfl
    exact yes.trans ⟨fun le => ⟨_,m.1,le⟩,fun ⟨j,p,le⟩ => Nat.le_trans (mono _ _ (m.2 j p)) le⟩

theorem cheaper_iff : Under (cheaper x y) k ↔ Under x k ∨ Under y k := by
  cases x <;> cases y <;> simp [cheaper] <;> omega

theorem fold_iff {α : Type} (xs : List α) (f : α → Option Nat) (a : Option Nat) :
    Under (xs.foldl (fun w z => cheaper w (f z)) a) k ↔
      Under a k ∨ ∃ z ∈ xs, Under (f z) k := by
  induction xs generalizing a with
  | nil => simp
  | cons u us ih => simp [ih,cheaper_iff,or_assoc]

theorem reduce_iff {α : Type} (xs : List α) (f : α → Option Nat) :
    Under (reduce xs f) k ↔ ∃ z ∈ xs, Under (f z) k := by
  simp [reduce,fold_iff]

end RCompress.Shared.Search
