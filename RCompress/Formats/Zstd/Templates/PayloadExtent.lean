import RCompress.Formats.Zstd.Huffman.Pairs.LiteralReader
import RCompress.Formats.Zstd.Huffman.Reduction.FullCompare

import RCompress.Formats.Zstd.LiteralEngine

namespace RCompress.Zstd.Templates
open Wire Huffman

def size (n : Nat) := if Literals.layout n then Pairs.fourSize n else Pairs.size n

def stream (a : Pairs.Origin) (xs : Bytes) :=
  if Literals.layout xs.length then Pairs.parallelWire a xs else Pairs.forward a xs

theorem packed {a : Pairs.Origin} {xs : Bytes} (ok : Pairs.Valid a xs) :
    stream a xs = Literals.packStreams (Pairs.book a) (Literals.layout xs.length) xs := by
  rw [stream,Literals.packStreams]
  split
  next large =>
    have := of_decide_eq_true large
    exact Pairs.parallelWire_eq ok (by omega)
  next => exact (Pairs.exact ok).1

theorem streamSize (a : Pairs.Origin) (xs : Bytes) : (stream a xs).length = size xs.length := by
  unfold stream size
  split
  next large =>
    have := of_decide_eq_true large
    exact Pairs.sizeFour _ (by omega)
  next => rw [Pairs.forward_eq,Pairs.sizeEq]

theorem encodable {n overhead : Nat} (lim : n ≤ 131072) (small : overhead ≤ 14) :
    Literals.Encodable n (overhead+size n) (Literals.layout n) := by
  have hi := (Pairs.block_bound lim).2.2
  simp only [size,Literals.layout,Literals.Encodable,decide_eq_true_eq]
  by_cases high : 1024 ≤ n
  · have low := (Pairs.span (n := n) (by omega)).1
    simp [high];omega
  · simp [high,Pairs.size];omega

theorem fee {n overhead : Nat} (small : overhead ≤ 14) (k : Nat) :
    (Literals.header k n (overhead+size n) (Literals.layout n)).length = Literals.fee n := by
  rw [Literals.header_cost]
  by_cases high : 1024 ≤ n
  · have eq : Literals.layout n = true := decide_eq_true high
    have hi := (Pairs.span (n := n) (by omega)).2
    unfold Pairs.size at hi
    simp only [size,eq,↓reduceIte,Nat.max_eq_left (by omega : overhead+Pairs.fourSize n ≤ n)]
  · simp [Literals.layout,Literals.fee,high,Nat.lt_of_not_ge high]

end RCompress.Zstd.Templates
