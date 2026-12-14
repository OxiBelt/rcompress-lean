import RCompress.Algorithms.MarginalCut
import RCompress.Algorithms.Earn

namespace RCompress.Marginal
open Deflate.Splice.EditBudget (spectrum)

def Domain (xs : List Nat) := ∀ g ∈ xs, g ∈ spectrum

structure Bins where
  nine : Nat := 0
  eight : Nat := 0
  seven : Nat := 0
  four : Nat := 0
  two : Nat := 0
  one : Nat := 0
  deriving Repr, DecidableEq, BEq

def bump (b : Bins) : Nat → Bins
  | 9 => {b with nine := b.nine+1}
  | 8 => {b with eight := b.eight+1}
  | 7 => {b with seven := b.seven+1}
  | 4 => {b with four := b.four+1}
  | 2 => {b with two := b.two+1}
  | 1 => {b with one := b.one+1}
  | _ => b

def totals (xs : List Nat) : Bins :=
  ⟨xs.count 9,xs.count 8,xs.count 7,xs.count 4,xs.count 2,xs.count 1⟩

def Bins.plus (a b : Bins) : Bins :=
  ⟨a.nine+b.nine,a.eight+b.eight,a.seven+b.seven,
   a.four+b.four,a.two+b.two,a.one+b.one⟩

def train (xs : List Nat) := xs.foldl bump {}

variable {xs : List Nat}

theorem byPosition (ok : Domain xs) (b : Bins) :
    xs.foldl bump b = b.plus (totals xs) := by
  induction xs generalizing b with
  | nil => cases b;simp [Bins.plus,totals]
  | cons g xs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp ok
    rw [List.foldl_cons,ih tail]
    simp [spectrum] at head
    rcases head with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp [Bins.plus,totals,bump,Nat.add_assoc,Nat.add_comm]

theorem train_eq (ok : Domain xs) : train xs = totals xs := by
  rw [train,byPosition ok];simp [Bins.plus]

def Bins.size (b : Bins) := b.nine+b.eight+b.seven+b.four+b.two+b.one

theorem census (ok : Domain xs) :
    let b := totals xs
    above 9 xs = 0 ∧
    above 8 xs = b.nine ∧
    above 7 xs = b.nine+b.eight ∧
    above 4 xs = b.nine+b.eight+b.seven ∧
    above 2 xs = b.nine+b.eight+b.seven+b.four ∧
    above 1 xs = b.nine+b.eight+b.seven+b.four+b.two ∧
    above 0 xs = b.size := by
  induction xs with
  | nil => decide
  | cons g xs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp ok
    have seq := ih tail
    simp [spectrum] at head
    rcases head with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;>
      simp (config := {decide := true}) only [Bins.size,above,totals,List.count_cons,List.countP_cons,
        ↓reduceIte] at seq ⊢ <;> omega

theorem room (ok : Domain xs) : (train xs).size ≤ xs.length := by
  have eq : above 0 xs = (totals xs).size := (census ok).2.2.2.2.2.2
  rw [train_eq ok,← eq];exact List.countP_le_length

end RCompress.Marginal
