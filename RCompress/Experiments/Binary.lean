import RCompress.Oracle.Optimal
import RCompress.Reference.Greedy

namespace RCompress.Experiments
open LZ

def words : Nat → List Bytes
  | 0 => [[]]
  | n + 1 =>
    let w := words n
    w.map (0 :: ·) ++ w.map (1 :: ·)

theorem words_length (n : Nat) : (words n).length = 2^n := by
  induction n <;> simp [words, *, Nat.pow_succ, Nat.mul_two]

theorem words_correct (n : Nat) (s : Bytes) :
    s ∈ words n ↔ s.length = n ∧ ∀ b ∈ s, b = 0 ∨ b = 1 := by
  induction n generalizing s with
  | zero => cases s <;> simp [words]
  | succ n ih =>
    cases s with
    | nil => simp [words]
    | cons x xs =>
      simp [words, ih, eq_comm (a := (0 : UInt8)), eq_comm (a := (1 : UInt8))]
      grind

theorem words_nodup (n : Nat) : (words n).Nodup := by
  induction n with
  | zero => simp [words]
  | succ n ih =>
    have f (x : UInt8) : ((words n).map (x :: ·)).Nodup :=
      List.Pairwise.map _ (by simp) ih
    rw [words, List.nodup_append]
    refine ⟨f _, f _, ?_⟩
    simp

def boundedWords (n : Nat) : List Bytes :=
  (List.range (n + 1)).flatMap words

theorem mem_boundedWords (n : Nat) (s : Bytes) :
    s ∈ boundedWords n ↔ s.length ≤ n ∧ ∀ b ∈ s, b = 0 ∨ b = 1 := by
  simp [boundedWords, List.mem_flatMap, words_correct]
  grind

/-- This workload fixes the token grammar, not a wire format. -/
def small : Limits := ⟨32768, 3, 258⟩

/-- A stylized local price for experiments with matches of length at most
    ten. Every match has the same price, independent of its distance. -/
def simpleBits (ts : List Token) : Nat :=
  (ts.map fun t => match t with
    | .lit _ => 8
    | .copy _ _ => 12).sum

def gap (s : Bytes) : Nat :=
  simpleBits (greedy small [] s) - simpleBits (best small [] s simpleBits)

def trap : Bytes := [0,0,0,1,0,0,0,0,0]

set_option maxHeartbeats 2000000 in
theorem trap_costs :
    simpleBits (greedy small [] trap) = 60 ∧
    simpleBits (best small [] trap simpleBits) = 52 := by
  decide +kernel

theorem trap_lower {ts : List Token} (valid : Expands small [] ts trap) :
    52 ≤ simpleBits ts := by
  rw [← trap_costs.2]
  exact best_min simpleBits valid

end RCompress.Experiments
