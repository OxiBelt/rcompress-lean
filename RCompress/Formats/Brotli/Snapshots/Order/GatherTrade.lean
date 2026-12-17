import RCompress.Formats.Brotli.Snapshots.Order.GatherLedger

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Tail

namespace Prune

namespace Ranges

namespace Scored
open Zeta

def Ledger.traffic (a : Ledger) : Gather → Nat
  | .immediate => a.early
  | .delayed => a.late

def Ledger.words (a : Ledger) : Gather → Nat
  | .immediate => a.peakEarly
  | .delayed => a.peakLate

def Dominates (a : Ledger) (x y : Gather) :=
  a.traffic x ≤ a.traffic y ∧ a.words x ≤ a.words y ∧
    (a.traffic x < a.traffic y ∨ a.words x < a.words y)

theorem lateWins {a : Ledger} (good : a.Balanced) :
    Dominates a .delayed .immediate ↔
    a.extra ≤ 2*a.waste ∧ (a.extra < 2*a.waste ∨ a.peakLate < a.peakEarly) := by
  simp only [Ledger.Balanced,Dominates,Ledger.traffic,Ledger.words] at *
  omega

theorem earlyWins {a : Ledger} (good : a.Balanced) :
    Dominates a .immediate .delayed ↔
    2*a.waste < a.extra ∧ a.peakEarly = a.peakLate := by
  simp only [Ledger.Balanced,Dominates,Ledger.traffic,Ledger.words] at *
  omega

def choose (a : Ledger) (cap : Nat) :=
  if a.peakEarly ≤ cap ∧ 2*a.waste < a.extra then Gather.immediate else Gather.delayed

theorem best {a : Ledger} {cap : Nat} (good : a.Balanced) (ok : a.peakLate ≤ cap) :
    let g := choose a cap
    a.words g ≤ cap ∧ ∀ other, a.words other ≤ cap →
      a.traffic g ≤ a.traffic other ∧ (a.traffic g = a.traffic other → a.words g ≤ a.words other) := by
  unfold Ledger.Balanced at good
  rw [choose]
  split
  · refine ⟨by simp only [Ledger.words];omega,?_⟩
    intro other
    cases other <;> simp only [Ledger.traffic,Ledger.words] <;> omega
  · refine ⟨ok,?_⟩
    intro other
    cases other <;> simp only [Ledger.traffic,Ledger.words] <;> omega

end Scored

end Ranges

end Prune

end Tail

end Pages

end RCompress.Brotli.Snapshots.OrderDP
