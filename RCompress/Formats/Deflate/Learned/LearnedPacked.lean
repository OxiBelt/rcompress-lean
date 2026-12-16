import RCompress.Formats.Deflate.Learned.LearnedQuote

import RCompress.Algorithms.FieldWindow

namespace RCompress.Deflate.Learned.Quote
open LZ RCompress.Wire RCompress.Zstd.Huffman.Fields

def slabOf (w : Nat) (xs : List Nat) := (pack (slab w id xs)).toArray

theorem slabBytes (w : Nat) (xs : List Nat) :
    (slabOf w xs).size = (w*xs.length+7)/8 := by
  rw [slabOf,List.size_toArray,pack_length,slab_size]

theorem access {xs : List Nat} {w i : Nat}
    (small : w ≤ 5) (bound : ∀ x ∈ xs, x < 2^w) (live : i < xs.length) :
    slice (slabOf w xs) (w*i) w = xs[i]?.getD 0 := by
  rw [List.getElem?_eq_getElem live,Option.getD_some]
  exact readSlab xs id (by omega) live (bound _ (List.getElem_mem live))

theorem twoBytes (a : Array UInt8) (k : Nat) {w : Nat} (small : w ≤ 5) :
    slice a k w = (half a (k/8) / 2^(k%8)) % 2^w := by
  rw [RCompress.Zstd.Huffman.Fields.slice,ite_eq_left (show k%8+w ≤ 16 by omega)]

structure Packed where
  literal : Array UInt8
  lengthFee : Array UInt8
  offset : Array UInt8

def compress (a : Tables) : Packed :=
  ⟨slabOf 4 a.literal.toList,slabOf 5 a.lengthFee.toList,slabOf 5 a.offset.toList⟩

def Packed.bytes (p : Packed) := p.literal.size+p.lengthFee.size+p.offset.size

theorem footprint (b : Model) : (compress (make b)).bytes = 307 := by
  obtain ⟨x,y,z⟩ := sizes b
  simp only [Packed.bytes,compress,slabBytes,Array.length_toList,x,y,z]

def Packed.lookup (a : Packed) : Token → Nat
  | .lit u => slice a.literal (4*u.toNat) 4
  | .copy d n => combine (slice a.lengthFee (5*(n-3)) 5)
      (slice a.offset (5*(Arithmetic.distance d).symbol) 5)

theorem same (b : Model) {t : Token} (ok : permitted fixedLL fixedD (some t)) :
    (compress (make b)).lookup t = read (make b) t := by
  obtain ⟨x,y,z⟩ := fits b
  obtain ⟨p,q,r⟩ := sizes b
  cases t with
  | lit u =>
    have live : u.toNat < (make b).literal.toList.length := by
      rw [Array.length_toList,p]
      exact u.toNat_lt
    rw [Packed.lookup,compress,read]
    dsimp only
    rw [access (by decide) x live,Array.getElem?_toList]
  | copy d n =>
    obtain ⟨lo,hi,pos,room,_⟩ := ok
    have len : n-3 < (make b).lengthFee.toList.length := by rw [Array.length_toList,q];omega
    have off : (Arithmetic.distance d).symbol < (make b).offset.toList.length := by
      rw [Array.length_toList,r,Arithmetic.distance_eq pos room]
      exact distance_range pos room
    simp only [Packed.lookup,compress,read,access (by decide) y len,
      access (by decide) z off,Array.getElem?_toList]

end RCompress.Deflate.Learned.Quote
