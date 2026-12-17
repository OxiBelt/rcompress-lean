import RCompress.Formats.Brotli.Snapshots.Order.CachedGuard

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Tail

namespace Prune

namespace Ranges

open Zeta

structure Cursor where
  table : Row
  state : State
  doubles : Nat

def start (n : Nat) (xs : List Nat) : Cursor :=
  ⟨seedRow xs,{best := plain n xs},0⟩

def step (v : Policy) (n : Nat) (xs : List Nat) (j : Nat) (a : Cursor) : Cursor :=
  let grows := j+1 == 2*a.table.width
  let b := update a.table j
  ⟨b,visit v n xs b (j+1) a.state,a.doubles + if grows then 1 else 0⟩

def Ready (xs : List Nat) (j : Nat) (a : Cursor) :=
  Band.Ready word xs (max 1 j) a.table ∧ a.table.width = 2^a.doubles

theorem base (n : Nat) (xs : List Nat) : Ready xs 0 (start n xs) :=
  ⟨first _,rfl⟩

variable {n j : Nat} {xs : List Nat} {a : Cursor}

theorem prepared (ok : Scope n xs) (h : Ready xs j a) :
    Band.Ready word xs (j+1) (update a.table j) := by
  cases j with
  | zero =>
    have never : 0+1 ≠ 2*a.table.width := by omega
    rw [update,Band.refresh,ite_eq_right never]
    exact h.1
  | succ j =>
    have le : 1 ≤ j+1 := by omega
    have ready := h.1
    rw [Nat.max_eq_right le] at ready
    exact next ok ready

theorem carry (v : Policy) (h : Ready xs j a) (n : Nat) :
    (step v n xs j a).table.width = 2^(step v n xs j a).doubles := by
  simp only [step,update,Band.refresh,beq_iff_eq]
  split
  next => simp [h.2,Nat.pow_succ,Nat.mul_comm]
  next => simpa using h.2

theorem maintains (v : Policy) (ok : Scope n xs) (h : Ready xs j a) :
    Ready xs (j+1) (step v n xs j a) := by
  rw [Ready,Nat.max_eq_right (by omega : 1 ≤ j+1)]
  exact ⟨prepared ok h,carry v h n⟩

theorem chargeStep (v : Policy) (ok : Scope n xs) (h : Ready xs j a) :
    (step v n xs j a).state = advance independent v n xs a.state (j+1) :=
  event v ok (prepared ok h) _

end Ranges

end Prune

end Tail

end Pages

end RCompress.Brotli.Snapshots.OrderDP
