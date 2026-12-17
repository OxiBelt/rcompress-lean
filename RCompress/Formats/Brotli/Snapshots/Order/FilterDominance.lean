import RCompress.Formats.Brotli.Snapshots.Order.FilterStability

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Tail

namespace Prune

def Stronger (h k : Filter) :=
  ∀ n u f, k.quote n u f ≤ h.quote n u f

theorem strongerZero (h : Filter) : Stronger h zeroBound := fun _ _ _ => Nat.zero_le _

def Less (a b : State) :=
  a.best = b.best ∧ a.cost.solved ≤ b.cost.solved ∧ a.cost.calls ≤ b.cost.calls

variable {h k : Filter} {n : Nat} {xs : List Nat} {a b : State}

theorem oneStep (v w : Policy) (s : Scope n xs) (tighter : Stronger h k)
    (old : Less a b) (u : Nat) :
    Less (advance h v n xs a u) (advance k w n xs b u) := by
  refine ⟨nextSame h k v w s u old.1,?_⟩
  obtain ⟨seq,lo,hi⟩ := old
  simp only [advance,check,seq]
  split
  next act =>
    have charge := uncached v w s act.1
    rw [charge]
    by_cases reject : b.best.bytes ≤ k.quote n u (family u xs)
    · have reject' := Nat.le_trans reject (tighter n u (family u xs))
      simp only [ite_eq_left reject,ite_eq_left reject',Meter.add]
      exact ⟨lo,hi⟩
    · simp only [ite_eq_right reject]
      split <;> simp only [Meter.add] <;> omega
  next => exact ⟨lo,hi⟩

theorem allSteps (v w : Policy) (s : Scope n xs) (tighter : Stronger h k)
    (old : Less a b) (us : List Nat) :
    Less (scan h v n xs a us) (scan k w n xs b us) := by
  induction us generalizing a b with
  | nil => exact old
  | cons u us ih => exact ih (oneStep v w s tighter old u)

theorem saves (v w : Policy) (s : Scope n xs) (tighter : Stronger h k) (us : List Nat) :
    Less (sweep h v n xs us) (sweep k w n xs us) :=
  allSteps v w s tighter ⟨rfl,Nat.le_refl _,Nat.le_refl _⟩ us

theorem direct (v : Policy) (s : Scope n xs) (us : List Nat) :
    Less (sweep independent v n xs us) (sweep zeroBound v n xs us) :=
  saves v v s (strongerZero _) us

end Prune

end Tail

end Pages

end RCompress.Brotli.Snapshots.OrderDP
