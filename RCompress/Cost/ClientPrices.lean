import RCompress.Cost.MaximumCut

namespace RCompress.Brotli.Common
open Retention

inductive Use where
  | concurrent
  | sequential
  deriving Repr, BEq, DecidableEq

def Use.add : Use → Nat → Nat → Nat
  | .concurrent,x,y => x+y
  | .sequential,x,y => max x y

def Use.charge (m : Use) : List Nat → Nat
  | [] => 0
  | j::js => m.add (size j) (m.charge js)

/-- A declaration is chosen independently for every occurrence.
    All occurrences must keep the same number of suffix bytes. -/
inductive Assignment (d c : Nat) : List Client → List Nat → Prop where
  | nil : c ≤ d → Assignment d c [] []
  | cons {x j xs js} : Client.Feasible x d c j → Assignment d c xs js →
      Assignment d c (x::xs) (j::js)

def Efficient (d : Nat) (xs : List Client) (m : Use) (c : Nat) :=
  ∃ js, Assignment d c xs js ∧
    ∀ z signs, Assignment d z xs signs → d-z ≤ d-c → m.charge signs ≤ m.charge js →
      z = c ∧ m.charge signs = m.charge js

def select (xs : List Client) (c : Nat) := xs.map fun x => x.choose c

def price (xs : List Client) (m : Use) (c : Nat) := m.charge (select xs c)

variable {xs : List Client} {js : List Nat} {d c z : Nat} {m : Use}

theorem cons {x : Client} :
    Supports d c (x::xs) ↔ x.Has d c ∧ Supports d c xs := by
  rw [Supports,Supports,List.forall_mem_cons]
  grind

theorem empty_cut (ok : Valid d xs) : Supports d 0 xs :=
  ⟨Nat.zero_le _,fun x h => Client.zero (ok x h)⟩

theorem Assignment.supports (yes : Assignment d c xs js) : Supports d c xs := by
  induction yes with
  | nil low => exact ⟨low,by simp⟩
  | cons h _ ih => exact Common.cons.mpr ⟨⟨_,h⟩,ih⟩

theorem realizes (ok : Valid d xs) (yes : Supports d c xs) :
    Assignment d c xs (select xs c) := by
  induction xs with
  | nil => exact .nil yes.1
  | cons x xs ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp ok
    obtain ⟨left,right⟩ := cons.mp yes
    exact .cons (Client.least a left).1 (ih b right)

theorem Assignment.lower (ok : Valid d xs) (yes : Assignment d c xs js) (m : Use) :
    price xs m c ≤ m.charge js := by
  induction yes with
  | nil => exact Nat.le_refl _
  | @cons x j xs js h _ ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp ok
    have cheap := ih b
    have smaller := (Retention.compare h.2.1).mpr (Client.minimum h)
    unfold price select at *
    cases m <;> simp only [List.map_cons,Use.charge,Use.add] at * <;> omega

theorem efficient_iff (ok : Valid d xs) :
    Efficient d xs m c ↔ Supports d c xs ∧
      ∀ z, Supports d z xs → c < z → price xs m c < price xs m z := by
  constructor
  · rintro ⟨js,yes,top⟩
    refine ⟨yes.supports,?_⟩
    intro z available lt
    have bound := yes.lower ok m
    by_cases low : price xs m z ≤ price xs m c
    · have same := (top _ _ (realizes ok available) (by omega) (Nat.le_trans low bound)).1
      omega
    · omega
  · rintro ⟨yes,strict⟩
    refine ⟨_,realizes ok yes,?_⟩
    intro z signs rival le cheap
    have cost := rival.lower ok m
    have cap := yes.1
    have low := rival.supports.1
    change m.charge signs ≤ price xs m c at cheap
    by_cases lt : c < z
    · have gt := strict z rival.supports lt;omega
    · have eq : z = c := by omega
      subst z
      exact ⟨rfl,Nat.le_antisymm cheap cost⟩

end RCompress.Brotli.Common
