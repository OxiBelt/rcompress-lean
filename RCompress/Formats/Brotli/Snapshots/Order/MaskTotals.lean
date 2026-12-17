import RCompress.Formats.Brotli.Snapshots.Order.MaskDecode

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Tail

namespace Prune

namespace Ranges

namespace Scored
open Zeta

/-- Marginal mask transfers after seed and doubling. A logical page word includes the tail.
    One eager store and one read for pricing are charged for every such word. -/
structure Ledger where
  early : Nat := 0
  late : Nat := 0
  extra : Nat := 0
  waste : Nat := 0
  peakEarly : Nat := 0
  peakLate : Nat := 0
  deriving BEq, Repr

def Ledger.add (a : Ledger) (q r : Nat) (paid : Bool) : Ledger :=
  ⟨a.early+r+2*q,
   a.late+r+(if paid then r+q else 0),
   a.extra+(if paid then r-q else 0),
   a.waste+(if paid then 0 else q),
   max a.peakEarly q,
   if paid then max a.peakLate q else a.peakLate⟩

def Ledger.Balanced (a : Ledger) :=
  a.early+a.extra = a.late+2*a.waste ∧ a.peakLate ≤ a.peakEarly

theorem init : Ledger.Balanced {} := ⟨rfl,Nat.le_refl _⟩

theorem next {a : Ledger} (good : a.Balanced) (q r : Nat) (le : q ≤ r) (paid : Bool) :
    (a.add q r paid).Balanced := by
  cases paid <;> simp only [Ledger.Balanced,Ledger.add,Bool.false_eq_true,↓reduceIte] at * <;> omega

def recordCost (a : Ledger) (len u : Nat) (paid : Bool) :=
  if live u len then a.add (Page.amount (8*u) len) (readsAt len u) paid else a

theorem slots (len u : Nat) :
    Page.amount (8*u) len ≤ readsAt len u ∧ readsAt len u ≤ 2*Page.amount (8*u) len := by
  simp only [readsAt]
  split <;> omega

theorem invest {a : Ledger} (ok : a.Balanced) (len u : Nat) (paid : Bool) :
    (recordCost a len u paid).Balanced := by
  rw [recordCost]
  split
  · exact next ok _ _ (slots len u).1 paid
  · exact ok

theorem boundary {a : Ledger} (good : a.Balanced) :
    (a.early < a.late ↔ 2*a.waste < a.extra) ∧
    (a.late < a.early ↔ a.extra < 2*a.waste) := by
  unfold Ledger.Balanced at good
  omega

end Scored

end Ranges

end Prune

end Tail

end Pages

end RCompress.Brotli.Snapshots.OrderDP
