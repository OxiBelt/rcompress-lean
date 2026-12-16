import RCompress.Formats.Zstd.Huffman.Pairs.StreamLayout

namespace RCompress.Zstd.Huffman.Pairs
open Wire PrefixCode

def slice (xs : Bytes) (i : Nat) :=
  let c := chunk xs.length
  (xs.drop (i*c)).take c

def parallelWire (a : Origin) (xs : Bytes) :=
  let raw := fun i => forward a (slice xs i)
  let rest := xs.drop (3*chunk xs.length)
  jump xs.length ++ raw 0 ++ raw 1 ++ raw 2 ++ forward a rest

variable {a : Origin} {xs : Bytes}

theorem covered (ok : Valid a xs) (i : Nat) : Valid a (slice xs i) :=
  fun x hit => ok x ((List.drop_sublist ..).subset ((List.take_sublist ..).subset hit))

theorem sliceCount (lo : 6 ≤ xs.length) {i : Nat} (hi : i ≤ 2) :
    (slice xs i).length = chunk xs.length := by
  have lim := (chunk_bounds lo).1
  have := Nat.mul_le_mul_right (chunk xs.length) hi
  simp only [slice,List.length_take,List.length_drop]
  omega

theorem exactSlice (lo : 6 ≤ xs.length) {i : Nat} (hi : i ≤ 2) (a : Origin) :
    (forward a (slice xs i)).length = width xs.length := by
  rw [forward_eq,sizeEq,sliceCount lo hi,width]

theorem parallelWire_eq (ok : Valid a xs) (lo : 6 ≤ xs.length) :
    parallelWire a xs = writeFour (book a).alphabet xs := by
  have tail : Valid a (xs.drop (3*chunk xs.length)) :=
    fun x hit => ok x ((List.drop_sublist ..).subset hit)
  have one (i : Nat) := (exact (covered ok i)).1
  have count (i : Nat) (le : i ≤ 2) :
      (writeStream (book a).alphabet (slice xs i)).length = width xs.length := by
    rw [← one,exactSlice lo le]
  change jump xs.length ++ forward a (slice xs 0) ++ forward a (slice xs 1) ++
    forward a (slice xs 2) ++ forward a (xs.drop (3*chunk xs.length)) =
      joinFour (writeStream _ (slice xs 0)) (writeStream _ (slice xs 1))
        (writeStream _ (slice xs 2)) (writeStream _ _)
  rw [one,one,one,(exact tail).1,joinFour,count 0 (by decide),count 1 (by decide),
    count 2 (by decide),jump]

theorem sizeFour (a : Origin) (lo : 6 ≤ xs.length) :
    (parallelWire a xs).length = fourSize xs.length := by
  simp only [parallelWire,List.length_append,jump_length,exactSlice lo (i := 0) (by decide),
    exactSlice lo (i := 1) (by decide),exactSlice lo (i := 2) (by decide)]
  rw [forward_eq,sizeEq,List.length_drop,fourSize,lastCount]
  omega

theorem four (ok : Valid a xs) (lo : 6 ≤ xs.length) (limit : xs.length ≤ 131072) :
    Four (book a).alphabet xs.length xs (parallelWire a xs) := by
  rw [parallelWire_eq ok lo]
  exact four_exact.mp (four_roundtrip (support.mpr ok) lo limit
    ((book a).maxWidth (by change 4 ≤ 11;decide)))

end RCompress.Zstd.Huffman.Pairs
