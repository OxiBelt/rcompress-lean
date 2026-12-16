import RCompress.Formats.Deflate.Coupled.NibbleDecode

namespace RCompress.Deflate.Coupled.Nibble
open RCompress.Deflate.Dynamic LZ Wire PrefixCode

def push (a : Window) (out : Array UInt8) : Bytes → Array UInt8
  | [] => out.push (fuse 15 0)
  | [x] => out.push (fuse (offset a x) 15)
  | x::y::xs => push a (out.push (lane a (x,y))) xs

def store (a : Window) (xs : Bytes) := push a (Packed.direct a).toArray xs

theorem push_eq (a : Window) (out : Array UInt8) (xs : Bytes) :
    (push a out xs).toList = out.toList ++ payloadBytes a xs := by
  match xs with
  | [] | [_] => rw [push,payloadBytes,Array.toList_push]
  | x::y::zs =>
    rw [push,push_eq a _ zs,Array.toList_push,List.append_assoc,List.singleton_append,payloadBytes]

theorem materialized (a : Window) (xs : Bytes) : (store a xs).toList = encode a xs := by
  rw [store,push_eq,Packed.fast,List.toList_toArray,encode]

theorem allocation (a : Window) (xs : Bytes) :
    (store a xs).size = (tier a).bytes + xs.length/2+1 ∧
    (store a xs).size ≤ 14+xs.length/2 := by
  have h := congrArg List.length (materialized a xs)
  rw [Array.length_toList,sizeExact] at h
  have := span a
  omega

theorem roundtrip {a : Window} {xs : Bytes} (ok : Within a xs) (mode : Probe.Mode)
    (k : Nat) : strict mode k (store a xs).toList =
      if xs.length ≤ k then some xs else none := by
  rw [strict_exact,materialized]
  simpa using inflateEq ok k []

end RCompress.Deflate.Coupled.Nibble
