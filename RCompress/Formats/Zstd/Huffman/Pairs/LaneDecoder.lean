import RCompress.Formats.Zstd.Huffman.Pairs.LaneEncoder

namespace RCompress.Zstd.Huffman.Pairs
open Wire PrefixCode

def layout (n : Nat) (raw : Bytes) :=
  6 ≤ n ∧ width n < 2^(8*2) ∧ raw.length = fourSize n ∧ raw.take 6 = jump n
instance (n : Nat) (raw : Bytes) : Decidable (layout n raw) := by unfold layout;infer_instance

def lanes (a : Origin) (n : Nat) (payload : Bytes) : Option Bytes := do
  let (u,r) ← cut (width n) payload
  let (v,r) ← cut (width n) r
  let (s,t) ← cut (width n) r
  let x ← read a (chunk n) u
  let y ← read a (chunk n) v
  let z ← read a (chunk n) s
  let w ← read a (lastCount n) t
  return x ++ y ++ z ++ w

def decodeFour (a : Origin) (n : Nat) (raw : Bytes) : Option Bytes :=
  if layout n raw then lanes a n (raw.drop 6) else none

theorem preceded {n : Nat} (lo : 6 ≤ n) (fits : width n < 2^(8*2))
    (a : Origin) (payload : Bytes) :
    readFour (book a).alphabet n (jump n ++ payload) = lanes a n payload := by
  simp only [readFour,Nat.not_lt.mpr lo,↓reduceIte,jump,List.append_assoc,
    readLittle_emit fits,Option.bind_eq_bind,Option.bind_some,lanes,lastCount,exactRead]

theorem decodeFour_eq (a : Origin) (n : Nat) (raw : Bytes) :
    decodeFour a n raw = readFour (book a).alphabet n raw := by
  rw [decodeFour]
  split
  next good =>
    obtain ⟨lo,fit,_,h⟩ := good
    rw [← preceded lo fit,← h,List.take_append_drop]
  next no =>
    cases h : readFour (book a).alphabet n raw with
    | none => rfl
    | some xs => exact (no (fixedLayout (four_exact.mp h))).elim

theorem recovers {a : Origin} {xs : Bytes} (ok : Valid a xs) (lo : 6 ≤ xs.length)
    (lim : xs.length ≤ 131072) : decodeFour a xs.length (parallelWire a xs) = some xs := by
  rw [decodeFour_eq]
  exact four_exact.mpr (four ok lo lim)

end RCompress.Zstd.Huffman.Pairs
