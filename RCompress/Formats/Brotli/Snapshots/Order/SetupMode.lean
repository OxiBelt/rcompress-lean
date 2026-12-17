import RCompress.Formats.Brotli.Snapshots.Order.CoverageTrade

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Zeta

inductive Mode
  | linear | u8 | u16
  deriving DecidableEq, Repr, BEq

namespace Mode

def bytes (n : Nat) : Mode → Nat
  | .linear => 0
  | .u8 => 2^n
  | .u16 => 2*2^n

def legal (b : Nat) : Mode → Prop
  | .linear => True
  | .u8 => b < 256
  | .u16 => b < 65536

instance (b : Nat) (m : Mode) : Decidable (legal b m) := by
  cases m <;> simp only [legal] <;> infer_instance

def fitsBudget (n b cap : Nat) (m : Mode) := legal b m ∧ bytes n m ≤ cap

instance (n b cap : Nat) (m : Mode) : Decidable (fitsBudget n b cap m) := by
  unfold fitsBudget;infer_instance

def work (r : Rates) (n t b : Nat) : Mode → Nat
  | .linear => r.scan n t b
  | .u8 | .u16 => r.grid n t b

def pick (r : Rates) (n t b cap : Nat) : Mode :=
  if r.grid n t b < r.scan n t b then
    if fitsBudget n b cap .u8 then .u8
    else if fitsBudget n b cap .u16 then .u16 else .linear
  else .linear

def Least (r : Rates) (n t b cap : Nat) (m : Mode) :=
  fitsBudget n b cap m ∧ ∀ other, fitsBudget n b cap other →
    work r n t b m ≤ work r n t b other ∧
    (work r n t b m = work r n t b other → bytes n m ≤ bytes n other)

theorem minimum (r : Rates) (n t b cap : Nat) :
    Least r n t b cap (pick r n t b cap) := by
  have triv : fitsBudget n b cap .linear := ⟨trivial,Nat.zero_le _⟩
  rw [pick]
  split
  · split
    next ok =>
      refine ⟨ok,?_⟩
      intro m _
      cases m <;> simp only [work,bytes] <;> omega
    next bad =>
      split
      next ok =>
        refine ⟨ok,?_⟩
        intro m h
        cases m with
        | linear => simp only [work,bytes];omega
        | u8 => exact (bad h).elim
        | u16 => exact ⟨Nat.le_refl _,fun _ => Nat.le_refl _⟩
      next big =>
        refine ⟨triv,?_⟩
        intro m h
        cases m with
        | linear => exact ⟨Nat.le_refl _,fun _ => Nat.le_refl _⟩
        | u8 => exact (bad h).elim
        | u16 => exact (big h).elim
  · refine ⟨triv,?_⟩
    intro m _
    refine ⟨?_,fun _ => Nat.zero_le _⟩
    cases m <;> simp only [work] <;> omega

def run (s : Summary) : Mode → Cell
  | .linear => Pages.apply s
  | .u8 => byte.optimize s
  | .u16 => word.optimize s

theorem faithful (s : Summary) {m : Mode} (ok : legal s.pages.length m) :
    run s m = Pages.apply s := by
  cases m with
  | linear => rfl
  | u8 => exact Counter.unchangedOrder ((byteSafe _).mpr ok)
  | u16 => exact Counter.unchangedOrder ((wordSafe _).mpr ok)

theorem safe (s : Summary) (r : Rates) (cap : Nat) :
    run s (pick r s.count 1 s.pages.length cap) = Pages.apply s :=
  faithful s (minimum ..).1.1

end Mode

end Zeta

end Pages

end RCompress.Brotli.Snapshots.OrderDP
