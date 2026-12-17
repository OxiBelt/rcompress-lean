import RCompress.Formats.Zlib.Preset.ProjectedDecode

namespace RCompress.Zlib.Preset
open Wire LZ

namespace Catalogue
open Signature

namespace Project
open Deflate

/-- A reference instrumentation of the short-circuiting answer fold. -/
structure Count where
  answer : Answer
  called : Nat
  positive : Nat
  deriving BEq, Repr

variable {α : Type}

def measure (f : α → Option Bytes) : Answer → List α → Count
  | a,[] => ⟨a,0,0⟩
  | a,x::xs =>
    if a = .ambiguous then ⟨.ambiguous,0,0⟩
    else
      let y := f x
      let rest := measure f (a.add y) xs
      ⟨rest.answer,rest.called+1,rest.positive+y.isSome.toNat⟩

theorem instrument (f : α → Option Bytes) (a : Answer) (xs : List α) :
    let m := measure f a xs
    m.answer = Catalogue.reduce f a xs ∧ m.positive ≤ m.called ∧ m.called ≤ xs.length ∧
      (m.answer ≠ .ambiguous → m.called = xs.length) := by
  induction xs generalizing a with
  | nil => exact ⟨rfl,Nat.le_refl _,Nat.le_refl _,fun _ => rfl⟩
  | cons x xs ih =>
    simp only [measure,Catalogue.reduce,List.length_cons]
    split
    · simp
    · have h := ih (a.add (f x))
      have le : (f x).isSome.toNat ≤ 1 := by cases (f x).isSome <;> decide
      exact ⟨h.1,Nat.add_le_add h.2.1 le,Nat.succ_le_succ h.2.2.1,
        fun ne => congrArg Nat.succ (h.2.2.2 ne)⟩

def Consistent (f g : α → Option Bytes) (a b : Answer) (xs : List α) :=
  ∀ n, (Catalogue.reduce f a (xs.take n) = .ambiguous ↔
    Catalogue.reduce g b (xs.take n) = .ambiguous)

theorem sameCalls {f g : α → Option Bytes} {a b : Answer} {xs : List α}
    (eq : Consistent f g a b xs) :
    (measure f a xs).called = (measure g b xs).called := by
  induction xs generalizing a b with
  | nil => rfl
  | cons x xs ih =>
    have now : a = .ambiguous ↔ b = .ambiguous := eq 0
    by_cases done : a = .ambiguous
    · simp [measure,done,now.mp done]
    · have next := mt now.mpr done
      have rest : Consistent f g (a.add (f x)) (b.add (g x)) xs := by
        intro i
        simpa only [List.take_succ_cons,Catalogue.reduce,ite_eq_right done,ite_eq_right next]
          using eq (i+1)
      simp only [measure,ite_eq_right done,ite_eq_right next,ih rest]

end Project

end Catalogue

end RCompress.Zlib.Preset
