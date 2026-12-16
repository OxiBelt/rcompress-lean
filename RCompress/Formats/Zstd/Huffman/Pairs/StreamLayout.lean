import RCompress.Formats.Zstd.Huffman.Pairs.LengthMarker

namespace RCompress.Zstd.Huffman.Pairs
open Wire PrefixCode

def lastCount (n : Nat) := n-3*chunk n
def width (n : Nat) := size (chunk n)
def fourSize (n : Nat) := 6 + 3*width n + size (lastCount n)
def jump (n : Nat) :=
  let v := little 2 (width n)
  v ++ v ++ v

theorem jump_length (n : Nat) : (jump n).length = 6 := by simp [jump]

theorem field (n : Nat) : width n < 2^(8*2) ↔ n ≤ 524276 := by
  unfold width size chunk
  omega

theorem block_bound {n : Nat} (lim : n ≤ 131072) :
    width n ≤ 16385 ∧ width n < 2^(8*2) ∧ fourSize n ≤ 65546 := by
  unfold fourSize width lastCount size chunk
  omega

def overhead (n : Nat) :=
  if n%8 = 2 ∨ n%8 = 4 then 7 else if n%8 = 1 ∨ n%8 = 3 then 8 else 9

theorem price {n : Nat} (min : 6 ≤ n) :
    fourSize n = size n + overhead n := by
  unfold fourSize width lastCount size chunk overhead
  split <;> first | omega | (split <;> omega)

theorem span {n : Nat} (min : 6 ≤ n) :
    size n+7 ≤ fourSize n ∧ fourSize n ≤ size n+9 := by
  rw [price min]
  unfold overhead
  split <;> first | omega | (split <;> omega)

theorem streamSize {a : Origin} {n : Nat} {xs bs : Bytes}
    (h : Stream (book a).alphabet n xs bs) : bs.length = size n :=
  requiredBytes (a := a) (stream_exact.mpr h)

theorem fixedLayout {a : Origin} {n : Nat} {xs bs : Bytes}
    (h : Four (book a).alphabet n xs bs) :
    6 ≤ n ∧ width n < 2^(8*2) ∧ bs.length = fourSize n ∧ bs.take 6 = jump n := by
  cases h with
  | streams min j k l p q r s =>
    obtain ⟨fit,rfl⟩ := leField_iff.mp j
    obtain ⟨_,rfl⟩ := leField_iff.mp k
    obtain ⟨_,rfl⟩ := leField_iff.mp l
    rw [streamSize p] at fit
    refine ⟨min,fit,?_,?_⟩
    · simp only [List.length_append,little_length,streamSize p,streamSize q,streamSize r,
        streamSize s,fourSize,width,lastCount]
      omega
    · rw [streamSize p,streamSize q,streamSize r]
      simp only [List.append_assoc]
      have lead (tail : Bytes) : (jump n ++ tail).take 6 = jump n := by
        rw [← jump_length n,List.take_left]
      simpa only [jump,width,List.append_assoc] using lead (_++(_++(_++_)))

end RCompress.Zstd.Huffman.Pairs
