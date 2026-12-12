import RCompress.Pipeline.ZstdScreen

namespace RCompress.Zstd.Preview

/-- A counts all proposed commands, P the commands priced by the
    quotient, W the commands in the final compressed winner. -/
structure Traffic where
  allCommands : Nat := 0
  forecast : Nat := 0
  winner : Nat := 0
  allBytes : Nat := 0
  winningBytes : Nat := 0
  guards : Nat := 0
  deriving Repr

structure Bill where
  guards : Nat
  lookups : Nat
  bytes : Nat
  deriving Repr, DecidableEq

def Traffic.eager (t : Traffic) : Bill := ⟨0,3*t.allCommands,t.allBytes⟩
def Traffic.defer (t : Traffic) : Bill := ⟨0,2*t.allCommands+3*t.winner,t.winningBytes⟩
def Traffic.screened (t : Traffic) : Bill := ⟨t.guards,2*t.forecast+3*t.winner,t.winningBytes⟩

def Bill.total (b : Bill) (bytePrice : Nat) := b.guards + b.lookups + bytePrice*b.bytes

theorem wins (t : Traffic) (p : Nat) (small : t.winningBytes ≤ t.allBytes) :
    t.screened.total p < t.eager.total p ↔
      t.guards + 2*t.forecast + 3*t.winner < 3*t.allCommands + p*(t.allBytes-t.winningBytes) := by
  simp only [Traffic.screened,Traffic.eager,Bill.total,Nat.mul_sub]
  have := Nat.mul_le_mul_left p small
  omega

theorem screen_win (t : Traffic) (p : Nat) :
    t.screened.total p < t.defer.total p ↔ t.guards < 2*(t.allCommands-t.forecast) := by
  simp only [Traffic.screened,Traffic.defer,Bill.total]
  omega

theorem purely_indexed (t : Traffic) :
    t.defer.total 0 < t.eager.total 0 ↔ 3*t.winner < t.allCommands := by
  simp only [Traffic.defer,Traffic.eager,Bill.total]
  omega

def dominates (x y : Bill) :=
  x.guards ≤ y.guards ∧ x.lookups ≤ y.lookups ∧ x.bytes ≤ y.bytes ∧ x ≠ y

instance (x y : Bill) : Decidable (dominates x y) := by unfold dominates;infer_instance

def frontier (plans : List (String × Bill)) :=
  plans.filter fun x => plans.all fun y => decide (¬ dominates y.2 x.2)

theorem frontier_exact {plans : List (String × Bill)} {x : String × Bill} :
    x ∈ frontier plans ↔ x ∈ plans ∧ ¬ ∃ y ∈ plans, dominates y.2 x.2 := by
  simp [frontier,List.all_eq_true]

end RCompress.Zstd.Preview
