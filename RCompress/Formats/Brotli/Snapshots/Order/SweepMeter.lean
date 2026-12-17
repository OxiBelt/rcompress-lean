import RCompress.Formats.Brotli.Snapshots.Order.CompleteSweep

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Tail

namespace Prune

def Meter.trials (m : Meter) := m.rejected+m.solved
def Meter.visits (m : Meter) := m.outside+m.trials

def relevant (len : Nat) (us : List Nat) := us.countP fun u => decide (live u len)

variable (h : Filter) (v : Policy) (n : Nat) (xs : List Nat)

theorem examined (a : State) (u : Nat) :
    let m := (advance h v n xs a u).cost
    m.trials = a.cost.trials + (if live u xs.length then 1 else 0) ∧
      m.visits = a.cost.visits+1 := by
  simp only [advance,check]
  split
  · split <;> simp only [Meter.add,Meter.visits,Meter.trials] <;> omega
  · simp only [Meter.add,Meter.visits,Meter.trials];omega

theorem accounted (a : State) (us : List Nat) :
    let m := (scan h v n xs a us).cost
    m.trials = a.cost.trials + relevant xs.length us ∧
      m.visits = a.cost.visits+us.length := by
  induction us generalizing a with
  | nil => exact ⟨rfl,rfl⟩
  | cons u us ih =>
    have one := examined h v n xs a u
    have rest := ih (advance h v n xs a u)
    change (scan h v n xs (advance h v n xs a u) us).cost.trials = _ ∧
      (scan h v n xs (advance h v n xs a u) us).cost.visits = _
    simp only [relevant,List.countP_cons,decide_eq_true_eq,List.length_cons] at rest ⊢
    omega

theorem exact (us : List Nat) :
    let m := (sweep h v n xs us).cost
    m.trials = relevant xs.length us ∧ m.visits = us.length := by
  have a := accounted h v n xs { best := plain n xs } us
  simpa [Meter.visits,Meter.trials,sweep] using a

theorem uniquePeriods (len : Nat) : relevant len (periods len) = (len-1)/8 := by
  have full : relevant len (periods len) = (periods len).length := by
    apply List.countP_eq_length.mpr
    intro u hu
    exact decide_eq_true (included.mp hu)
  rw [full,periods,List.length_map,List.length_range]

end Prune

end Tail

end Pages

end RCompress.Brotli.Snapshots.OrderDP
