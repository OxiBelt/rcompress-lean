import RCompress.Cost.GainSlope

namespace RCompress.Marginal

/-- Counts at or above each positive reward, possibly saturated. -/
structure Layers where
  g1 : Nat
  g2 : Nat
  g4 : Nat
  g7 : Nat
  g8 : Nat
  g9 : Nat
  deriving DecidableEq, Repr, BEq, Inhabited

def layers (cap : Nat) (xs : List Nat) : Layers :=
  ⟨min cap (above 0 xs),min cap (above 1 xs),min cap (above 3 xs),
    min cap (above 6 xs),min cap (above 7 xs),min cap (above 8 xs)⟩

def Layers.query (r : Layers) (k : Nat) :=
  min k r.g1 + min k r.g2 + 2*min k r.g4 + 3*min k r.g7 + min k r.g8 + min k r.g9

def Layers.merge (cap : Nat) (a b : Layers) : Layers :=
  ⟨min cap (a.g1+b.g1),min cap (a.g2+b.g2),min cap (a.g4+b.g4),
    min cap (a.g7+b.g7),min cap (a.g8+b.g8),min cap (a.g9+b.g9)⟩

theorem merged (cap : Nat) (xs ys : List Nat) :
    Layers.merge cap (layers cap xs) (layers cap ys) = layers cap (xs++ys) := by
  simp only [Layers.merge,layers,above,List.countP_append,Layers.mk.injEq];omega

theorem sameBudget {cap k : Nat} (le : k ≤ cap) (xs : List Nat) :
    (layers cap xs).query k = (layers k xs).query k := by
  simp only [Layers.query,layers,← Nat.min_assoc,Nat.min_eq_left le,Nat.min_self]

variable {xs ys : List Nat}

theorem gaps (ok : Domain xs) : above 3 xs = above 2 xs ∧ above 6 xs = above 4 xs := by
  induction xs with
  | nil => exact ⟨rfl,rfl⟩
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp ok
    have base := ih tail
    simp [Deflate.Splice.EditBudget.spectrum] at head
    simp only [above,List.countP_cons,decide_eq_true_eq] at base ⊢
    repeat' first | omega | split

set_option maxHeartbeats 800000 in
theorem formula (ok : Domain xs) (k : Nat) :
    (layers k xs).query k = optimum xs k := by
  rw [← query_eq ok,train_eq ok]
  obtain ⟨_,a,b,c,d,e,f⟩ := census ok
  obtain ⟨small,medium⟩ := gaps ok
  simp only [Layers.query,layers,← Nat.min_assoc,Nat.min_self,small,medium,a,b,c,d,e,f,
    Bins.size,Bins.query,Bins.cut]
  repeat' split
  all_goals simp (config := {decide := true}) only [Bins.surplus,Nat.reduceSub,Nat.mul_zero,
    Nat.mul_one,Nat.one_mul] <;> omega

theorem price {k cap : Nat} (ok : Domain xs) (le : k ≤ cap) :
    (layers cap xs).query k = optimum xs k := by rw [sameBudget le,formula ok]

theorem sufficient (a : Domain xs) (b : Domain ys) (cap : Nat) :
    layers cap xs = layers cap ys ↔ ∀ k ≤ cap, optimum xs k = optimum ys k := by
  constructor
  · intro eq k le
    rw [← price a le,← price b le,eq]
  · intro eq
    simp only [layers,capped a b eq]

end RCompress.Marginal
