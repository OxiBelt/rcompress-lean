import RCompress.Algorithms.Reservation.GrowthCheckpoint

namespace RCompress.LZ.Reservation

namespace Buffer

/-- Only unissued allocations and the latest invoice survive.
    The prefix included in the invariant is a proof witness. -/
structure Control where
  pending : List Nat
  bill : Bill
  deriving Repr, DecidableEq

def init (plan : List Nat) : Control := ⟨plan.reverse,empty⟩

def Ready (c : Control) (w n : Nat) (plan : List Nat) :=
  ∃ past, Steps w plan ∧ plan = c.pending.reverse++past ∧
    Active n past ∧ c.bill = current past

def request (c : Control) (used : Nat) : Control :=
  if used < c.bill.held then c else
    match c.pending with
    | [] => c
    | y::ys => ⟨ys,⟨y,c.bill.held+y,c.bill.writes+y⟩⟩

variable {c : Control} {w n : Nat} {plan : List Nat}

theorem initial (valid : Steps w plan) : Ready (init plan) w 0 plan :=
  ⟨[],valid,by simp [init],rfl,rfl⟩

theorem Ready.billEq (ok : Ready c w n plan) :
    c.bill = atDemand n plan ∧ n ≤ c.bill.held ∧ c.bill.held ≤ w := by
  obtain ⟨past,ord,eq,live,charge⟩ := ok
  subst plan
  rw [charge]
  have h := consistent ord live
  exact ⟨h.1.symm,h.2⟩

theorem Ready.endIff (ok : Ready c w n plan) : c.pending = [] ↔ c.bill.held = w := by
  obtain ⟨past,ord,eq,live,charge⟩ := ok
  rw [charge,(fields past).1]
  subst plan
  cases left : c.pending with
  | nil =>
    rw [left,List.reverse_nil,List.nil_append] at ord
    exact iff_of_true rfl ord.last
  | cons y ys =>
    rw [left,List.reverse_cons,List.append_assoc,List.singleton_append] at ord
    have := stillDue ord
    simp;omega

end Buffer

end RCompress.LZ.Reservation
