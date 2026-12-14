import RCompress.Algorithms.GainLayers

namespace RCompress.Marginal
open Deflate.Splice.EditBudget (spectrum)

def Layers.Legal (v : Layers) (cap : Nat) :=
  v.g1 ≤ cap ∧ v.g2 ≤ v.g1 ∧ v.g4 ≤ v.g2 ∧
  v.g7 ≤ v.g4 ∧ v.g8 ≤ v.g7 ∧ v.g9 ≤ v.g8

def top (n : Nat) : Layers := ⟨n,n,n,n,n,n⟩

theorem ordered (cap : Nat) (xs : List Nat) : (layers cap xs).Legal cap := by
  have := higher (by decide : 0 ≤ 1) xs
  have := higher (by decide : 1 ≤ 3) xs
  have := higher (by decide : 3 ≤ 6) xs
  have := higher (by decide : 6 ≤ 7) xs
  have := higher (by decide : 7 ≤ 8) xs
  unfold Layers.Legal layers
  dsimp only;omega

theorem full {cap : Nat} {s : Layers} (ok : s.Legal cap) (high : s.g9 = cap) :
    s = top cap := by
  cases s
  simp only [Layers.Legal,top,Layers.mk.injEq] at *
  omega

theorem absorb (cap : Nat) (v : Layers) : Layers.merge cap (top cap) v = top cap := by
  simp [Layers.merge,top]

def advance (n : Nat) (s : Layers) (g : Nat) :=
  let next := fun a t => if t ≤ g then min n (a+1) else a
  Layers.mk (next s.g1 1) (next s.g2 2) (next s.g4 4)
    (next s.g7 7) (next s.g8 8) (next s.g9 9)

theorem advance_eq (cap : Nat) (xs : List Nat) (g : Nat) :
    advance cap (layers cap xs) g = layers cap (xs++[g]) := by
  simp only [advance,layers,above,List.countP_append,List.countP_singleton,decide_eq_true_eq,
    Layers.mk.injEq]
  repeat' first | omega | constructor | split

def fill (cap : Nat) (s : Layers) : List Nat → Layers
  | [] => s
  | x::xs => if s.g9 = cap then s else fill cap (advance cap s x) xs

theorem filled (cap : Nat) (xs ys : List Nat) :
    fill cap (layers cap xs) ys = layers cap (xs++ys) := by
  induction ys generalizing xs with
  | nil => rw [fill,List.append_nil]
  | cons y ys ih =>
    rw [fill]
    split
    next done =>
      have eq := full (ordered ..) done
      rw [← merged,eq,absorb]
    next => rw [advance_eq,ih,List.append_assoc];rfl

def pack (cap : Nat) (xs : List Nat) := fill cap (top 0) xs

theorem pack_eq (cap : Nat) (xs : List Nat) : pack cap xs = layers cap xs := by
  rw [pack,show top 0 = layers cap [] by simp [layers,above,top],filled];rfl

theorem frozen (cap : Nat) {xs : List Nat} (ok : Domain xs) :
    (∀ ys, Domain ys → ∀ k ≤ cap, optimum (xs++ys) k = optimum xs k) ↔
      cap ≤ above 8 xs := by
  have law (ys : List Nat) (h : Domain ys) : Domain (xs++ys) :=
    List.forall_mem_append.mpr ⟨ok,h⟩
  constructor
  · intro fix
    have good : Domain [9] := by simp [Domain,spectrum]
    have eq := capped (law _ good) ok (fix [9] good) 8
    simp [above] at eq ⊢;omega
  · intro le ys h
    have eq := full (ordered cap xs) (Nat.min_eq_left le)
    apply (sufficient (law ys h) ok cap).mp
    rw [← merged,eq,absorb]

end RCompress.Marginal
