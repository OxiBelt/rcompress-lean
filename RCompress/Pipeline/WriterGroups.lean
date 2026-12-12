import RCompress.Core.Writer

namespace RCompress.Wire.Grouping

structure State where
  used : Nat := 0
  drains : Nat := 0
  deriving Repr, DecidableEq, BEq

def State.keep (s : State) (w : Nat) := {s with used := s.used+w}
def State.release (s : State) (w : Nat) : State := ⟨s.used%8+w,s.drains+1⟩

/-- Count only drains that actually write complete bytes, including
    the optional final drain. Final partial-byte handling depends only
    on the final phase and is invariant across schedules. -/
def State.total (s : State) := s.drains + if 8 ≤ s.used then 1 else 0

inductive Move (capacity : Nat) (s : State) (w : Nat) : State → Prop where
  | keep : s.used+w ≤ capacity → Move capacity s w (s.keep w)
  | release : 8 ≤ s.used → s.used%8+w ≤ capacity → Move capacity s w (s.release w)

inductive Schedule (capacity : Nat) : State → List Nat → State → Prop where
  | nil {s} : Schedule capacity s [] s
  | cons {s t u w widths} : Move capacity s w t → Schedule capacity t widths u →
      Schedule capacity s (w::widths) u

def next (capacity : Nat) (s : State) (w : Nat) :=
  if s.used+w ≤ capacity then s.keep w else s.release w

def plan (capacity : Nat) (s : State) (widths : List Nat) := widths.foldl (next capacity) s

/-- The counters can tie only if the greedy buffer is no fuller.
    Congruence of occupied sizes is needed when the leading plan
    spends an extra drain and catches up. -/
def Ahead (s t : State) :=
  s.used%8 = t.used%8 ∧ (s.drains < t.drains ∨ (s.drains = t.drains ∧ s.used ≤ t.used))

variable {capacity w : Nat} {s t u : State} {widths : List Nat}

theorem next_ok (s : State) (space : w+7 ≤ capacity) :
    Move capacity s w (next capacity s w) := by
  rw [next]
  split
  · exact .keep (by assumption)
  · exact .release (by omega) (by omega)

theorem invariant (ok : Ahead s t) (choice : Move capacity t w u) :
    Ahead (next capacity s w) u := by
  unfold Ahead at *
  rw [next]
  cases choice <;> split <;>
    simp only [State.keep,State.release,Nat.mod_add_mod] <;> omega

theorem legal (s : State) (space : ∀ n ∈ widths, n+7 ≤ capacity) :
    Schedule capacity s widths (plan capacity s widths) := by
  induction widths generalizing s with
  | nil => exact .nil
  | cons a as ih =>
    obtain ⟨small,rest⟩ := List.forall_mem_cons.mp space
    exact .cons (next_ok _ small) (ih _ rest)

theorem best (ahead : Ahead s t) (spec : Schedule capacity t widths u) :
    Ahead (plan capacity s widths) u := by
  induction spec generalizing s with
  | nil => exact ahead
  | cons action _ ih => exact ih (invariant ahead action)

theorem terminal (ok : Ahead s t) :
    s.drains ≤ t.drains ∧ s.total ≤ t.total ∧ s.used%8 = t.used%8 := by
  unfold Ahead at ok
  unfold State.total
  split <;> split <;> omega

theorem optimal (spec : Schedule capacity s widths u) :
    let chosen := plan capacity s widths
    chosen.drains ≤ u.drains ∧ chosen.total ≤ u.total ∧ chosen.used%8 = u.used%8 :=
  terminal (best ⟨rfl,.inr ⟨rfl,Nat.le_refl _⟩⟩ spec)

theorem move_accounting (choice : Move capacity s w t) :
    t.used ≤ capacity ∧ t.used%8 = (s.used+w)%8 ∧
    t.drains ≤ s.drains+1 ∧ 8*t.drains+t.used ≤ 8*s.drains+s.used+w := by
  cases choice <;> simp only [State.keep,State.release,Nat.mod_add_mod,true_and] <;> omega

theorem work (schedule : Schedule capacity s widths t) (fits : s.used ≤ capacity) :
    t.used ≤ capacity ∧ t.used%8 = (s.used+widths.sum)%8 ∧
    t.drains ≤ s.drains+widths.length ∧ 8*t.drains+t.used ≤ 8*s.drains+s.used+widths.sum := by
  induction schedule with
  | nil => simp [fits]
  | cons action _ ih =>
    obtain ⟨cap,phase,steps,bits⟩ := move_accounting action
    obtain ⟨endCap,rest,count,bound⟩ := ih cap
    rw [List.sum_cons,List.length_cons,← Nat.add_assoc]
    exact ⟨endCap,by rw [rest,← Nat.mod_add_mod,phase,Nat.mod_add_mod],by omega,by omega⟩

end RCompress.Wire.Grouping
