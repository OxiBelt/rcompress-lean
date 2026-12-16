import RCompress.Formats.Zstd.Reverse.DeferredPrior

namespace RCompress.Zstd.Backward.Deferred
open Anchor

structure Entry where
  prior : Prior
  target : Nat
  positive : Bool
  last : Bool
  deriving Repr, BEq, DecidableEq, Inhabited

namespace Entry

def Valid (x : Entry) := x.prior.valid ∧ ¬x.prior.has x.target

instance (x : Entry) : Decidable x.Valid := by unfold Valid;infer_instance

def start (d : Nat) (last : Bool) : Entry := ⟨.zero,d,false,last⟩

def literals (x : Entry) (l : Nat) : Nat :=
  if x.positive then 1 else if x.prior = .zero then l else 0

def value (x : Entry) (r : Repeats) (l : Nat) : Nat :=
  least (x.prior.enter r) ⟨x.literals l,x.target⟩

def pay (x : Entry) (r : Repeats) (l : Nat) := charge x.last (x.value r l)

theorem fresh (d : Nat) (last : Bool) : (start d last).Valid := by simp [Valid,start,Prior.valid,Prior.has]

theorem origin (d : Nat) (last : Bool) (r : Repeats) (l : Nat) :
    (start d last).pay r l = charge last (least r ⟨l,d⟩) := rfl

theorem floor (x : Entry) (r : Repeats) (l : Nat) :
    charge x.last 1 ≤ x.pay r l ∧ x.pay r l ≤ charge x.last (x.target+3) := by
  refine ⟨cost_mono _ (Anchor.positive ..),cost_mono _ ?_⟩
  have h := Anchor.alphabet (x.prior.enter r) ⟨x.literals l,x.target⟩
  unfold value
  simp only at h
  omega

theorem irrelevant {x : Entry} (known : x.prior ≠ .zero) (r : Repeats) (p q : Nat) :
    x.pay r p = x.pay r q := by simp [pay,value,literals,known]

theorem binary (x : Entry) (r : Repeats) (p q : Nat) (same : p = 0 ↔ q = 0) :
    x.pay r p = x.pay r q := by
  have equivalence : (x.literals p = 0) = (x.literals q = 0) := by
    unfold literals
    repeat' first | rfl | split | exact propext same
  simp only [pay,value,least,equivalence]

end Entry
end RCompress.Zstd.Backward.Deferred
