import RCompress.Cost.FloorThreshold
import RCompress.Cost.HeaderFloor

namespace RCompress.Deflate.Dynamic
open Wire PrefixCode

def Breaks (header ending : Nat) :=
  83 ≤ header ∧ 87 ≤ header+ending ∧
    (header+ending = 87 →
      (header = 86 ∧ ending = 1) ∨ (header = 84 ∧ ending = 3) ∨ (header = 83 ∧ ending = 4))

theorem HeaderSpec.complete_minimum {b : Books} {bs : Bits} (h : HeaderSpec .complete b bs) :
    Breaks bs.length (b.ll.word 256).length := by
  cases h with
  | @trees m head code desc l d path legal =>
    obtain ⟨v,rfl⟩ := meta_encoding.mp desc
    unfold Metadata.valid at v
    have one := legal.1
    have h := fieldRequirements (b := b) (by omega) (by omega) path legal
    have size : (b.ll.word 256).length = width b.literals 256 := book_size ..
    rw [List.length_append,meta_size,size]
    unfold Breaks
    by_cases large : 18 ≤ m.fields.length
    · omega
    by_cases tiny : m.fields.length < 8
    · have := Floor.manyLeaves path legal tiny;omega
    by_cases many : 50 ≤ code.length
    · omega
    have fee := Floor.threshold path legal (by omega) (by omega) (by omega) (by omega)
    unfold Floor.minimumCharge at fee
    repeat' first | omega | split at fee

theorem full_floor {b : Books} {bs data : Bits} {ts : List LZ.Token}
    (h : HeaderSpec .complete b bs) (code : BodySpec b.ll b.dd ts data) :
    90+ts.length ≤ 3+bs.length+data.length := by
  have low := h.complete_minimum.2.1
  have := bodyFloor code;omega

end RCompress.Deflate.Dynamic
