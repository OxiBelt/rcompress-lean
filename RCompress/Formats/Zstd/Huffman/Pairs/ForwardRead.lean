import RCompress.Formats.Zstd.Huffman.Pairs.LiteralStream

namespace RCompress.Zstd.Huffman.Pairs
open Wire PrefixCode

/-- Scan in physical byte order and prepend to the destination. -/
def readInto (a : Origin) (out : Bytes) : Nat → Bytes → Option Bytes
  | 0, [u] => if u = 1 then some out else none
  | 1, [u] => if hi u = 1 then some (restore a (lo u)::out) else none
  | n+2, u::us => readInto a (restore a (hi u) :: restore a (lo u) :: out) n us
  | _, _ => none

def read (a : Origin) := readInto a []

theorem step {a : Origin} {x y : UInt8} (p : Inside a x) (q : Inside a y)
    (out : Bytes) (n : Nat) (bs : Bytes) :
    readInto a out (n+2) (lane a x y :: bs) = readInto a (y::x::out) n bs := by
  obtain ⟨loX,eqX⟩ := shift p
  obtain ⟨loY,eqY⟩ := shift q
  obtain ⟨left,right⟩ := split loX loY
  rw [readInto,lane,left,right,eqX,eqY]

theorem decoded {a : Origin} {xs : Bytes} (ok : Valid a xs) (out : Bytes) :
    readInto a out xs.length (place a xs) = some (xs.reverse ++ out) := by
  match xs with
  | [] => simp [place,readInto]
  | [x] =>
    obtain ⟨small,eq⟩ := shift (ok x List.mem_cons_self)
    obtain ⟨l,r⟩ := split small (show 1 < 16 by decide)
    simp [place,readInto,l,r,eq]
  | x::y::zs =>
    obtain ⟨p,more⟩ := List.forall_mem_cons.mp ok
    obtain ⟨q,tail⟩ := List.forall_mem_cons.mp more
    rw [List.length_cons,List.length_cons,place,step p q,decoded tail]
    simp

theorem round {a : Origin} {xs : Bytes} (ok : Valid a xs) :
    read a xs.length (forward a xs) = some xs := by
  have v : Valid a xs.reverse := fun x e => ok x (List.mem_reverse.mp e)
  have h := decoded v []
  rw [List.length_reverse,List.reverse_reverse,List.append_nil] at h
  rw [read,forward_eq,encode]
  exact h

end RCompress.Zstd.Huffman.Pairs
