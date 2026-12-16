import RCompress.Formats.Zstd.Huffman.Pairs.BackwardPayload

namespace RCompress.Zstd.Huffman.Pairs
open Wire PrefixCode

/-- Consume only complete pairs. The public writer removes an odd
    leading symbol before entering this loop. -/
def pushPairs (a : Origin) (out : Bytes) : Bytes → Bytes
  | [] | [_] => out
  | x::y::zs => pushPairs a (lane a y x :: out) zs

def forward (a : Origin) : Bytes → Bytes
  | [] => [1]
  | x::xs => if xs.length%2 = 0 then pushPairs a [pair (offset a x) 1] xs
    else pushPairs a [1] (x::xs)

theorem accumulate (a : Origin) (prior xs : Bytes) (even : xs.length%2 = 0) :
    pushPairs a (place a prior) xs = place a (xs.reverse ++ prior) := by
  match xs with
  | [] => rw [pushPairs,List.reverse_nil,List.nil_append]
  | [_] => simp at even
  | x::y::zs =>
    have rem : zs.length%2 = 0 := by
      simp only [List.length_cons] at even
      omega
    rw [pushPairs,List.reverse_cons,List.reverse_cons,List.append_assoc,List.append_assoc,
      List.singleton_append,List.singleton_append,← accumulate _ _ _ rem,place]

theorem forward_eq (a : Origin) (xs : Bytes) : forward a xs = encode a xs := by
  cases xs with
  | nil => rw [forward,encode,List.reverse_nil,place]
  | cons x xs =>
    rw [forward,encode]
    split
    next good =>
      have h := accumulate a [x] xs good
      rw [place] at h
      rw [List.reverse_cons,h]
    next odd =>
      have h := accumulate a [] (x::xs) (by rw [List.length_cons];omega)
      rw [place,List.append_nil] at h
      exact h

theorem appends (a : Origin) (out xs : Bytes) :
    (pushPairs a out xs).length = out.length+xs.length/2 := by
  match xs with
  | [] | [_] => simp [pushPairs]
  | x::y::zs =>
    rw [pushPairs,appends]
    simp only [List.length_cons]
    omega

theorem exact {a : Origin} {xs : Bytes} (ok : Valid a xs) :
    forward a xs = writeStream (book a).alphabet xs ∧
    (forward a xs).length = size xs.length := by
  rw [forward_eq]
  exact ⟨encode_eq ok,sizeEq ..⟩

end RCompress.Zstd.Huffman.Pairs
