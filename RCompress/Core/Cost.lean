import Init

/-!
A partial order for one concrete research question. A parse is charged for
bits and sequential copy waves. Its history demand is the largest backward
distance in its instructions, not the actual peak allocation of a decoder.
-/

namespace RCompress

structure Cost where
  bits : Nat
  rounds : Nat
  history : Nat
  deriving Repr, DecidableEq, BEq, Inhabited

namespace Cost

def zero : Cost := ⟨0, 0, 0⟩

def thenDo (a b : Cost) : Cost :=
  ⟨a.bits + b.bits, a.rounds + b.rounds, max a.history b.history⟩

def NoWorse (a b : Cost) : Prop :=
  a.bits ≤ b.bits ∧ a.rounds ≤ b.rounds ∧ a.history ≤ b.history

instance (a b : Cost) : Decidable (NoWorse a b) := by
  unfold NoWorse
  infer_instance

@[simp] theorem zero_then (a : Cost) : zero.thenDo a = a := by
  simp [zero, thenDo]

@[simp] theorem then_zero (a : Cost) : a.thenDo zero = a := by
  simp [zero, thenDo]

theorem then_assoc (a b c : Cost) : (a.thenDo b).thenDo c = a.thenDo (b.thenDo c) := by
  simp [thenDo, Nat.add_assoc, Nat.max_assoc]

theorem NoWorse.refl (a : Cost) : NoWorse a a := by simp [NoWorse]

theorem NoWorse.trans {a b c : Cost} (ab : NoWorse a b) (bc : NoWorse b c) :
    NoWorse a c :=
  ⟨Nat.le_trans ab.1 bc.1, Nat.le_trans ab.2.1 bc.2.1, Nat.le_trans ab.2.2 bc.2.2⟩

theorem NoWorse.antisymm {a b : Cost} (ab : NoWorse a b) (ba : NoWorse b a) :
    a = b := by
  cases a
  cases b
  simp only [NoWorse] at ab ba
  congr <;> omega

theorem NoWorse.seq {a b c d : Cost} (ab : NoWorse a b) (cd : NoWorse c d) :
    NoWorse (a.thenDo c) (b.thenDo d) :=
  ⟨Nat.add_le_add ab.1 cd.1, Nat.add_le_add ab.2.1 cd.2.1, by
    simp only [thenDo]
    have := ab.2.2
    have := cd.2.2
    omega⟩

/-- Membership in the attainable Pareto frontier, ignoring multiplicity. -/
def Efficient (attainable : Cost → Prop) (c : Cost) : Prop :=
  attainable c ∧ ∀ d, attainable d → NoWorse d c → d = c

/-- Extensionally compare frontiers without assuming that minima exist. -/
theorem frontier_eq {small large : Cost → Prop}
    (sub : ∀ c, small c → large c)
    (cover : ∀ c, large c → ∃ d, small d ∧ NoWorse d c) (c : Cost) :
    Efficient small c ↔ Efficient large c := by
  constructor
  · rintro ⟨hc, minimal⟩
    refine ⟨sub _ hc, ?_⟩
    intro d hd dc
    obtain ⟨e, he, ed⟩ := cover d hd
    have ec := minimal e he (ed.trans dc)
    subst e
    exact dc.antisymm ed
  · rintro ⟨hc, minimal⟩
    obtain ⟨d, hd, dc⟩ := cover c hc
    have eq := minimal d (sub _ hd) dc
    subst d
    exact ⟨hd, fun e he => minimal e (sub _ he)⟩

end Cost
end RCompress
