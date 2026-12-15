import RCompress.Algorithms.BidSearch
import RCompress.Cost.SlotProbes

namespace RCompress.PrefixCode.Bid

def peak (xs : List Nat) := xs.max?.getD 0
def goal (b : Nat) (xs : List Nat) (p : Nat) := decide (need b p xs ≤ 2^b)
def find (b : Nat) (xs : List Nat) := search (goal b xs) 0 (atLevel (peak xs) b)
def price (b : Nat) (xs : List Nat) := (find b xs).1

structure Source (b : Nat) (xs : List Nat) : Prop where
  depth : 0 < b
  weights : Positive xs
  size : 2 ≤ xs.length
  capacity : xs.length ≤ 2^b

variable {xs : List Nat} {b p : Nat}

theorem highest (source : Source b xs) :
    0 < peak xs ∧ peak xs ∈ xs ∧ ∀ x ∈ xs, x ≤ peak xs := by
  cases hit : xs.max? with
  | none =>
    have := source.size
    rw [List.max?_eq_none_iff.mp hit] at this
    contradiction
  | some m =>
    rw [peak,hit,Option.getD_some]
    obtain ⟨mem,le⟩ := List.max?_eq_some_iff.mp hit
    exact ⟨source.weights _ mem,mem,le⟩

theorem enough (source : Source b xs) :
    goal b xs (atLevel (peak xs) b) = true := by
  have maxValue := (highest source).2.2
  have all : ∀ f ∈ xs, atLevel f b ≤ atLevel (peak xs) b :=
    fun f mem => Nat.mul_le_mul_left _ (maxValue f mem)
  rw [goal,decide_eq_true_eq,sufficient source.depth source.weights all]
  exact source.capacity

theorem found (source : Source b xs) :
    Cut (goal b xs) 0 (atLevel (peak xs) b) (find b xs) :=
  cut (goal b xs) 0 _ (.inl rfl) (by rw [Nat.zero_add];exact enough source)

theorem fits (source : Source b xs) : need b (price b xs) xs ≤ 2^b :=
  of_decide_eq_true (found source).hit

theorem too_much (source : Source b xs) (lt : p < price b xs) : 2^b < need b p xs := by
  have earlier : price b xs = 0 ∨ goal b xs (price b xs-1) = false := (found source).before
  have no := earlier.resolve_left (by omega)
  rw [goal,decide_eq_false_iff_not] at no
  have le := downward b source.weights (show p ≤ price b xs-1 by omega)
  omega

theorem threshold (source : Source b xs) (p : Nat) :
    goal b xs p = true ↔ price b xs ≤ p := by
  rw [goal,decide_eq_true_eq]
  exact ⟨fun ok => Nat.le_of_not_gt fun lt => Nat.not_lt_of_le ok (too_much source lt),
    fun le => Nat.le_trans (downward b source.weights le) (fits source)⟩

end RCompress.PrefixCode.Bid
