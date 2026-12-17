import RCompress.Formats.Brotli.Snapshots.WeightTable
import RCompress.Formats.Brotli.Snapshots.ExactCardinality

namespace RCompress.Brotli.Snapshots
open Segment Segment.Lane

namespace Ordinal

abbrev Small := Array (Array UInt64)

@[noinline] def compile (k : Nat) : Small :=
  (build k).map fun row => row.cells.map UInt64.ofNat

def get (a : Small) : Table := fun n q =>
  (((a[n]?).getD #[])[slot q]?.getD 0).toNat

theorem shape (k : Nat) :
    (compile k).size = k ∧ ∀ i, i < k → ((compile k)[i]?.getD #[]).size = 12 := by
  refine ⟨by rw [compile,Array.size_map,height],?_⟩
  intro i lt
  rw [compile,Array.getElem?_map,stored lt,Option.map_some,Option.getD_some,Array.size_map]
  rfl

theorem countAt (n : Nat) {q : State} (valid : Valid q) :
    (fast n).cells[slot q]? = some (mass n q) := by
  rw [←fastEq,←countsEq n valid]
  have h : slot q < (counts n).size := by rw [Snapshots.size];exact (fits valid).1
  rw [Snapshots.read,Array.getElem?_eq_getElem h,Option.getD_some]

theorem packed {k : Nat} (le : k ≤ 32) : Sound (get (compile k)) k := by
  intro n lt q valid
  have fit : mass n q < 2^64 :=
    Nat.lt_of_le_of_lt (largest valid (by omega)) (by decide)
  rw [get,compile,Array.getElem?_map,stored lt,Option.map_some,Option.getD_some,
      Array.getElem?_map,countAt n valid,Option.map_some,Option.getD_some,
      UInt64.toNat_ofNat',Nat.mod_eq_of_lt fit]

def save (a : Small) (q : State) (xs : Bytes) : UInt64 :=
  UInt64.ofNat (rank (get a) q xs)

theorem lossless {k : Nat} (le : k ≤ 32) {xs : Bytes} (small : xs.length ≤ k)
    (within : xs.length ≤ 31) {q : State} (valid : Valid q) :
    (save (compile k) q xs).toNat = rank (get (compile k)) q xs := by
  rw [save,UInt64.toNat_ofNat']
  exact Nat.mod_eq_of_lt (Nat.lt_trans (fit (descend (packed le) small) valid)
    (Nat.lt_of_le_of_lt (largest valid within) (by decide)))

end Ordinal

end RCompress.Brotli.Snapshots
