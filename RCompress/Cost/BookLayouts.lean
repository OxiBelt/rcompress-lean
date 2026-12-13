import RCompress.Algorithms.FieldWindow

namespace RCompress.Zstd.Huffman.Fields
open Wire PrefixCode Numerals Forward

def standalone (b : Book) := (pack (raw (table b).toList)).toArray

def fieldAt (data : Array UInt8) (i : Nat) :=
  if 11*(i+1) ≤ 8*data.size then expand (load data (11*i)) else ⟨0,0⟩

variable {b : Book} {i : Nat}

theorem byteCount (b : Book) :
    (standalone b).size = (11*b.widths.length + 7)/8 := by
  rw [standalone,List.size_toArray,pack_length,raw_size,Array.length_toList,extent]

theorem field_eq (ok : Compact b) (i : Nat) :
    fieldAt (standalone b) i = lookup (table b) i := by
  have len := byteCount b
  rw [fieldAt]
  split
  next inside =>
    have valid : i < (table b).toList.length := by rw [Array.length_toList,extent];omega
    have eq : (table b).toList[i] = lookup (table b) i := by
      have here := List.getElem?_eq_getElem valid
      rw [Array.getElem?_toList] at here
      rw [lookup,here];rfl
    have fits := threshold ok i
    rw [standalone,readRank _ valid (by rw [eq];exact fits),eq]
    exact (forward fits).2
  next miss =>
    exact (absent b (by simp [width,List.getElem?_eq_none (by omega : b.widths.length ≤ i)])).symm

theorem smaller (b : Book) :
    (share b).letters.size + 2*(share b).directory.size < (standalone b).size ↔
      16*b.depth < 3*b.widths.length := by
  rw [footprint,byteCount];omega

inductive Storage where
  | independent (data : Array UInt8)
  | directory (data : Shared)

def Storage.read : Storage → Nat → Reservoir
  | .independent data => fieldAt data
  | .directory data => data.field

def Storage.amount : Storage → Nat
  | .independent data => data.size
  | .directory data => data.letters.size + 2*data.directory.size

/-- Select by logical payload bytes. Prefer independent lookup on ties. -/
def compact (b : Book) : Storage :=
  if 16*b.depth < 3*b.widths.length then .directory (share b)
  else .independent (standalone b)

theorem result (ok : Rich b) (i : Nat) : (compact b).read i = lookup (table b) i := by
  rw [compact]
  split
  · exact shared_eq ok i
  · exact field_eq ok.1 i

theorem amount (b : Book) :
    (compact b).amount = min (b.widths.length+2*b.depth) ((11*b.widths.length+7)/8) := by
  rw [compact]
  split
  · rw [Storage.amount,footprint];omega
  · rw [Storage.amount,byteCount];omega

theorem limit278 (ok : Rich b) : (compact b).amount ≤ 278 := by
  have := ok.1.1
  have := ok.1.2.1
  rw [amount];omega

/-- Even unbounded shared book metadata cannot lower the worst-case
    fixed identifier width if lookup uses only the book and identifier. -/
theorem shareMinimum {k : Nat} (put : Book → Nat → BitVec k)
    (read : Book → BitVec k → Reservoir)
    (decode : ∀ b, Rich b → ∀ i < b.widths.length,
      read b (put b i) = lookup (table b) i) : 8 ≤ k := by
  let b := Training.flat
  have ok : Rich b := by unfold Rich Compact b Training.flat;decide +kernel
  have word (i : Fin 256) : 0 < width b.widths i := by
    change 0 < width (List.replicate 256 8) i
    simp [width,i.isLt,-List.reduceReplicate]
  let f := fun i : Fin 256 => (put b i).toNat
  have inj (i j : Fin 256) (eq : f i = f j) : i = j := by
    have same := congrArg (read b) (show put b i = put b j from BitVec.eq_of_toNat_eq eq)
    have inside (u : Fin 256) : u.val < b.widths.length := by
      change u.val < (List.replicate 256 8).length
      rw [List.length_replicate];exact u.isLt
    rw [decode b ok i (inside i),decode b ok j (inside j),info i (word i),info j (word j)] at same
    have hit := Reservoir.mk.inj same
    have first := width_spec (word i)
    rw [hit.2] at first
    have equal := hit.1
    rw [hit.2] at equal
    exact Fin.ext (first.rank_unique (width_spec (word j)) equal)
  have lower : 256 ≤ 2^k :=
    (Numbering.numbers 256 (by decide)).minimum f inj _ (fun _ => BitVec.isLt _)
  apply Classical.byContradiction
  intro lt
  have := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : k ≤ 7);omega

end RCompress.Zstd.Huffman.Fields
