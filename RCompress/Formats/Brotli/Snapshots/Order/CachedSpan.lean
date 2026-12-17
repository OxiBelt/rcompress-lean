import RCompress.Formats.Brotli.Snapshots.Order.ResidentDouble

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Tail

namespace Prune

namespace Ranges

open Zeta
variable {α : Type} {c : Counter α} {n w u : Nat} {xs : List Nat} {a : Array α}

structure Band (α : Type) where
  width : Nat
  masks : Array α

def init (c : Counter α) (xs : List Nat) : Band α := ⟨1,seed c xs⟩

namespace Band

def Ready (c : Counter α) (xs : List Nat) (u : Nat) (b : Band α) :=
  Window b.width u ∧ Holds c xs b.width b.masks

def ask (c : Counter α) (b : Band α) (u i : Nat) :=
  twin (c.read b.masks) b.width u (u*i)

def refresh (c : Counter α) (b : Band α) (u : Nat) : Band α :=
  if u+1 = 2*b.width then
    ⟨2*b.width,resident c b.masks b.width⟩
  else b

theorem start (c : Counter α) (xs : List Nat) : Ready c xs 1 (init c xs) :=
  ⟨by change Window 1 1;unfold Window;decide,seeded c xs⟩

variable {b : Band α}

theorem answered (words : c.Exact (2^n-1)) (ok : xs ⊆ List.range n)
    (h : Ready c xs u b) (i : Nat) :
    ask c b u i = key (Page.chunk xs.toArray (8*u) i) := by
  have e : c.read b.masks = fun j => span xs j b.width := funext (load words ok h.2)
  rw [ask,e,pageQuery h.1]

theorem advanced (words : c.Exact (2^n-1)) (ok : xs ⊆ List.range n)
    (h : Ready c xs u b) :
    Ready c xs (u+1) (refresh c b u) := by
  have m := move h.1
  rw [refresh]
  split
  next yes =>
    rw [ite_eq_left yes] at m
    exact ⟨m,by rw [identical];exact doubled words ok h.2⟩
  next no =>
    rw [ite_eq_right no] at m
    exact ⟨m,h.2⟩

end Band

end Ranges

end Prune

end Tail

end Pages

end RCompress.Brotli.Snapshots.OrderDP
