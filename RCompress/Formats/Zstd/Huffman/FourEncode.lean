import RCompress.Formats.Zstd.Huffman.Streams

namespace RCompress.Zstd.Huffman
open Wire

def joinFour (s1 s2 s3 s4 : Bytes) :=
  little 2 s1.length ++ little 2 s2.length ++ little 2 s3.length ++ s1 ++ s2 ++ s3 ++ s4

def writeFour (a : Alphabet) (xs : Bytes) :=
  let k := chunk xs.length
  let lane := fun i => writeStream a ((xs.drop (i*k)).take k)
  joinFour (lane 0) (lane 1) (lane 2) (writeStream a (xs.drop (3*k)))

theorem spell_length {a : Alphabet} {xs : Bytes} (ok : Supported a xs)
    (max : ∀ b : UInt8, a.active b.toNat → (a.word b.toNat).length ≤ 11) :
    (spell a xs).length ≤ xs.length * 11 := by
  induction xs with
  | nil => simp [spell]
  | cons x xs ih =>
    have top := max x (ok _ (List.mem_cons_self ..))
    have tail := ih fun y h => ok y (List.mem_cons_of_mem _ h)
    unfold spell at *
    rw [List.flatMap_cons,List.length_append,List.length_cons,Nat.succ_mul]
    omega

theorem four_roundtrip {a : Alphabet} {xs : Bytes} (ok : Supported a xs)
    (min : 6 ≤ xs.length) (limit : xs.length ≤ 131072)
    (max : ∀ b : UInt8, a.active b.toNat → (a.word b.toNat).length ≤ 11) :
    readFour a xs.length (writeFour a xs) = some xs := by
  let k := chunk xs.length
  have available : 3*k ≤ xs.length := (chunk_bounds min).1
  let part (i : Nat) := (xs.drop (i*k)).take k
  let tail := xs.drop (3*k)
  have supports (i) : Supported a (part i) :=
    fun b hb => ok b ((List.drop_sublist ..).subset ((List.take_sublist ..).subset hb))
  have supportsTail : Supported a tail := fun b hb => ok b ((List.drop_sublist ..).subset hb)
  have sz (i) (le : i ≤ 2) : (part i).length = k := by
    have := Nat.mul_le_mul_right k le
    unfold part
    rw [List.length_take,List.length_drop]
    omega
  have lane (i) (le : i ≤ 2) : Stream a (chunk xs.length) (part i) (writeStream a (part i)) :=
    ⟨sz i le,_,spelled_iff.mpr ⟨supports i,rfl⟩,rfl⟩
  have short (i) (le : i ≤ 2) : (writeStream a (part i)).length < 2^(8*2) := by
    have l := spell_length (supports i) max
    rw [sz i le] at l
    rw [writeStream,Reverse.finish_size]
    omega
  have last : Stream a (xs.length-3*k) tail (writeStream a tail) :=
    ⟨List.length_drop,_,spelled_iff.mpr ⟨supportsTail,rfl⟩,rfl⟩
  have result := Four.streams min
    (leField_iff.mpr ⟨short 0 (by decide),rfl⟩)
    (leField_iff.mpr ⟨short 1 (by decide),rfl⟩)
    (leField_iff.mpr ⟨short 2 (by decide),rfl⟩)
    (lane 0 (by decide)) (lane 1 (by decide)) (lane 2 (by decide)) last
  have all : part 0 ++ part 1 ++ part 2 ++ tail = xs := by
    have next (i : Nat) : part i ++ xs.drop ((i+1)*k) = xs.drop (i*k) := by
      rw [Nat.succ_mul,← List.drop_drop]
      exact List.take_append_drop ..
    rw [List.append_assoc,List.append_assoc]
    unfold tail
    rw [next 2,next 1,next 0]
    simp
  rw [all] at result
  exact four_exact.mpr result

theorem Book.maxWidth (b : Book) (max : b.depth ≤ 11) (x : UInt8)
    (ok : b.alphabet.active x.toNat) : (b.alphabet.word x.toNat).length ≤ 11 := by
  change (PrefixCode.word .longerFirst b.widths x.toNat).length ≤ 11
  rw [PrefixCode.book_size]
  exact Nat.le_trans ((PrefixCode.width_spec ok).depth_le b.ok) max

end RCompress.Zstd.Huffman
