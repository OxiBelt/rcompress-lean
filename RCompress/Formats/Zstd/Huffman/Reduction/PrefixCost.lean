import RCompress.Formats.Zstd.Huffman.Reduction.TailMinimum

namespace RCompress.Zstd.Huffman.Reduction
open Wire FSE Alternating

def room (m : Nat) (x y : Int) := m-x.natAbs-y.natAbs

def prefixFee (m : Nat) (x y : Int) :=
  charge m x + (if x = 0 then 2 else 0) + charge (m-x.natAbs) y

theorem additive (m : Nat) (x y : Int) (ps : Distribution) (active : y ≠ 0) :
    (putCounts m (x::y::ps)).length =
      prefixFee m x y + (putCounts (room m x y) ps).length := by
  by_cases e : x = 0
  · subst x
    rw [putCounts]
    simp only [↓reduceIte,peel,ite_eq_right active]
    rw [putCounts,ite_eq_right active]
    have tag : (zeros 0).length = 2 := by rw [zeros,ite_eq_left (by decide),low_length]
    simp only [prefixFee,room,charge,Int.natAbs_zero,Nat.sub_zero,↓reduceIte,
      List.length_append,tag,Nat.add_assoc]
    rfl
  · rw [putCounts,ite_eq_right e,putCounts,ite_eq_right active]
    simp only [prefixFee,room,charge,ite_eq_right e,Nat.add_zero,List.length_append,Nat.add_assoc]

theorem cheaper {x y : Int} {ps qs : Distribution} {log : Nat} (on : y ≠ 0)
    (le : (putCounts (room (2^log) x y) qs).length ≤
      (putCounts (room (2^log) x y) ps).length) :
    (Description.mk log (x::y::qs)).bytes.length ≤
      (Description.mk log (x::y::ps)).bytes.length := by
  simp only [Description.bytes,pack_length,List.length_append,low_length,additive _ _ _ _ on]
  omega

end RCompress.Zstd.Huffman.Reduction
