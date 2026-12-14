import RCompress.Algorithms.BlockBypass
import RCompress.Core.SparseWitness

namespace RCompress.Zstd.Compact.Challenge
open Wire.Observation Literals.Short

def physical (xs : Bytes) := xs.length ≤ 131072

def cut (xs : Bytes) := physical xs ∧ (divide xs).isSome = true

def amount (xs : Bytes) := forecast .firstByte ⟨true,2,xs.length,xs⟩
def changed (xs : Bytes) := decide (amount xs ≠ 0)

def score (x : Witness) := predict .firstByte 2 x.size x.sample

/-- Whether the literal header and its declared region fit.
    This check intentionally does not decode entropy data. -/
def checked (x : Witness) := match note (x.sample 0 5) with
  | some (h,d) => decide (d+h.packed ≤ x.size)
  | none => false

theorem frame (xs : Bytes) :
    physical xs ↔ Block.Valid 131072 ⟨true,2,xs.length,xs⟩ := by
  simp [physical,Block.Valid,Block.extent,blockLimit]

theorem fee (x : Witness) : amount x.bytes = score x := by
  have eq : x.sample = fun i n => (x.bytes.drop i).take n := funext fun i => funext (x.slice i)
  simp [amount,forecast,score,eq]

theorem complete (x : Witness) : (divide x.bytes).isSome = checked x := by
  rw [checked,x.slice,List.drop_zero]
  cases hit : divide x.bytes with
  | none =>
    cases eq : note (x.bytes.take 5) with
    | none => rfl
    | some result =>
      obtain ⟨h,d⟩ := result
      have bound := absent hit eq
      rw [Witness.length] at bound
      simp [Nat.not_le.mpr bound]
  | some result =>
    obtain ⟨h,a,r⟩ := result
    obtain ⟨len,front,ok,eq⟩ := divide_iff.mp hit
    have size := congrArg List.length eq
    rw [Witness.length,List.length_append,List.length_append] at size
    rw [eq,located ok];simp [show front.length+h.packed ≤ x.size by omega]

end RCompress.Zstd.Compact.Challenge
