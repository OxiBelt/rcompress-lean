import RCompress.Formats.Zlib.Preset.DistinctAnswers

namespace RCompress.Zlib.Preset
open Wire LZ

namespace Catalogue
open Signature

/-- Evaluate candidates until two distinct outputs have been found. -/
def reduce {α : Type} (decode : α → Option Bytes) : Answer → List α → Answer
  | a,[] => a
  | a,x::xs => if a = .ambiguous then .ambiguous else reduce decode (a.add (decode x)) xs

def Possible {α : Type} (f : α → Option Bytes) (xs : List α) (out : Bytes) :=
  ∃ x ∈ xs, f x = some out

variable {α : Type} (f : α → Option Bytes)

theorem exact {a : Answer} {p : Bytes → Prop} (ok : a.Exact p) (xs : List α) :
    (reduce f a xs).Exact (fun y => p y ∨ Possible f xs y) := by
  induction xs generalizing a p with
  | nil =>
    rw [reduce]
    exact Answer.congruent ok (by simp [Possible])
  | cons x xs ih =>
    rw [reduce]
    split
    next hit =>
      subst a
      obtain ⟨i,j,left,right,ne⟩ := ok
      exact ⟨i,j,.inl left,.inl right,ne⟩
    next =>
      have h := ih (Answer.extend ok (f x))
      apply Answer.congruent h
      intro y
      simp [Possible,or_assoc]

def solve {α : Type} (f : α → Option Bytes) (xs : List α) := reduce f .absent xs

theorem solution (xs : List α) : (solve f xs).Exact (Possible f xs) :=
  Answer.congruent (exact f Answer.initial xs) (by simp)

theorem invariant {β : Type} {g : β → Option Bytes} {xs : List α} {ys : List β}
    (same : ∀ x, Possible f xs x ↔ Possible g ys x) : solve f xs = solve g ys :=
  Answer.unique (Answer.congruent (solution f xs) same) (solution g ys)

theorem reorder {xs ys : List α} (perm : xs.Perm ys) : solve f xs = solve f ys := by
  apply invariant
  simp [Possible,perm.mem_iff]

end Catalogue

end RCompress.Zlib.Preset
