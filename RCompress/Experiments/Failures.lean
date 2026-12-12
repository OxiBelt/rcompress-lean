import RCompress.Algorithms.Scan

namespace RCompress.Experiments
open LZ

/-- Minimal legal length. At width one the two offsets have the same
    number of rounds. The second is cheaper but requires more history. -/
def reversedPrice : Token → Nat
  | .lit _ => 8
  | .copy d _ => if d = 2 then 10 else 11

def limited : Limits := ⟨3, 3, 3⟩

theorem nonmonotone_loss :
    let c : Cost := ⟨10,3,2⟩
    let score := directCharge reversedPrice 1
    c ∈ oracle limited [0,0] [0,0,0] (bill score) ∧
    c ∉ frontier (candidates (reduced limited 1) [0,0] [0,0,0] score) := by
  decide +kernel

/-- A toy offset-reuse discount. This is not Zstandard's wire price. -/
def reuseBits (prev : Nat) : List Token → Nat
  | [] => 0
  | .lit _ :: ts => 8 + reuseBits prev ts
  | .copy d _ :: ts => (if prev = d then 4 else 12) + reuseBits d ts

def reuseTrap : Bytes := [0,0,0,1,0,0,1]

def reuseOpt (g : Selector) :=
  ((paths g [0,0,0] reuseTrap reuseTrap.length).map (reuseBits 0)).min?

/-- The first distance-three match makes the final offset a repeat.
    Selecting only distance one loses the discount. -/
theorem stateful_loss :
    reuseOpt (full limited) = some 24 ∧ reuseOpt (reduced limited 1) = some 32 := by
  decide +kernel

/-- The divisor bound of 32 is tight for a sufficiently wide machine. -/
theorem thirty_two :
    let z : Bytes := List.replicate 258 0
    (probe ⟨32768, 3, 258⟩ 258 z z 258).keep.length = 32 := by
  intro z
  rw [probe_exact (by decide), ← filter_distances]
  have all : ∀ d ∈ through (min 32768 z.length),
      matchTest ⟨32768, 3, 258⟩ z z 258 d = true := by
    intro d hd
    simp only [mem_through, z, List.length_replicate] at hd
    apply run_hit 0 _ hd.1 (by omega)
    unfold Range
    simp only
    omega
  rw [List.filter_eq_self.mpr all]
  decide +kernel

end RCompress.Experiments
