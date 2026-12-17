import RCompress.Algorithms.Reservation.KnownHorizon
import RCompress.Algorithms.Reservation.Twice
import RCompress.Algorithms.Reservation.ReserveControls

namespace RCompress.LZ.Reservation
namespace Scheduled
open Buffer

/-- Window policy chosen explicitly per workload. -/
inductive Strategy
  | terminal
  | minimax
  | powers
  deriving DecidableEq, Repr

def Strategy.plan : Strategy → Nat → List Nat
  | .terminal => Inverse.Binary.schedule
  | .minimax => Joint.schedule 2 3 1
  | .powers => doubling

theorem Strategy.valid (s : Strategy) (w : Nat) :
    Valid (fixed 2 3 4) w (s.plan w) := by
  cases s with
  | terminal => exact (Inverse.doublesOptimal w).1
  | minimax =>
    exact Joint.achievable (by decide : 0 < 1) (by decide : Joint.Feasible 2 3 4 1) w
  | powers => exact twiceHeld w

theorem Strategy.legal (s : Strategy) (w : Nat) : Steps w (s.plan w) := (s.valid w).1

theorem Strategy.budget (s : Strategy) {w n : Nat} (pos : 0 < n) (le : n ≤ w) :
    let b := atDemand n (s.plan w)
    b.held ≤ 2*n ∧ b.peak ≤ 3*n ∧ b.writes ≤ 4*n := by
  have caps := (s.valid w).2 n pos le
  rw [fixedCap] at caps
  exact caps

private theorem logWidth (w : Nat) : (w+1).log2 ≤ w.log2+2 := by
  apply Nat.le_of_lt_succ
  rw [Nat.log2_lt (by omega : w+1 ≠ 0)]
  have lt := Nat.lt_log2_self (n := w)
  rw [Nat.pow_succ _ (w.log2+2),Nat.pow_succ _ (w.log2+1)]
  omega

theorem Strategy.depth (s : Strategy) (w : Nat) :
    (s.plan w).length ≤ w.log2+2 := by
  cases s with
  | terminal =>
    change (Inverse.Binary.schedule w).length ≤ _
    rw [Inverse.Binary.length,Inverse.Binary.depth]
    exact logWidth w
  | minimax =>
    have eq : Regret.Levels.emit Regret.Levels.twice w = Joint.schedule 2 3 1 w :=
      Regret.Levels.sameRule w 0 w []
    change (Joint.schedule 2 3 1 w).length ≤ _
    rw [← eq,(Regret.Levels.minimax w).2]
    exact logWidth w
  | powers => exact events w

theorem Strategy.created (s : Strategy) (w : Nat) :
    Holds (Buffer.create (s.plan w)) w (s.plan w) [] := atStart (s.legal w)

end Scheduled
end RCompress.LZ.Reservation
