import RCompress.Formats.Brotli.Snapshots.Order.LinkTable
import RCompress.Algorithms.Waves.ProbePermute

namespace RCompress.Brotli.Snapshots.OrderDP

open RCompress.LZ.Wave.Joint.Probe.Normal

/-- Independent factorial specification for tiny input alphabets. -/
def alternatives (n : Nat) := enumerate n (List.range n)

theorem offered {n : Nat} {order : List Nat} :
    order ∈ alternatives n ↔ order.Perm (List.range n) := permutations (List.length_range)

theorem existsOrder (n : Nat) : alternatives n ≠ [] :=
  List.ne_nil_of_mem (offered.mpr (List.Perm.refl (List.range n)))

def exhaustive (n : Nat) (gain : Reward) :=
  (alternatives n).maxOn (objective gain) (existsOrder n)

theorem oracle (n : Nat) (gain : Reward) :
    (exhaustive n gain).Perm (List.range n) ∧
    ∀ order, order.Perm (List.range n) → objective gain order ≤ objective gain (exhaustive n gain) :=
  ⟨offered.mp List.maxOn_mem,fun _ h => List.le_apply_maxOn_of_mem (offered.mpr h)⟩

theorem exactPrice {n : Nat} {gain : Reward} (alphabet : n ≤ 16)
    (reward : Bounded gain n (2^24-1)) :
    (packed.optimize n gain).total = objective gain (exhaustive n gain) := by
  obtain ⟨good,score,win⟩ := Codec.witness (certified alphabet reward)
  obtain ⟨ok,optimal⟩ := oracle n gain
  exact Nat.le_antisymm (by rw [score];exact optimal _ good) (win _ ok)

end RCompress.Brotli.Snapshots.OrderDP
