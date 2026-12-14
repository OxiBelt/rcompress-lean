import RCompress.Algorithms.PrefixWaves

namespace RCompress.Wire.FirstPad

structure Edit where
  prefixBytes : Bytes
  skip : Nat
  deriving Repr

def Edit.apply (p : Edit) (data : Array UInt8) := p.prefixBytes ++ data.toList.drop p.skip

def advise (data : Array UInt8) (old n : Nat) (fresh : Bits) (width : Nat) : Edit :=
  let span := work old fresh.length n
  let rounds := LZ.schedule width (extent fresh.length span)
  ⟨tiles data old span fresh rounds,extent old span⟩

theorem emit (data : Array UInt8) (old n : Nat) (fresh : Bits) (width : Nat) :
    (advise data old n fresh width).apply data = indexed data old n fresh width := rfl

theorem sizes (data : Array UInt8) (old n : Nat) (fresh : Bits) (width : Nat) :
    (advise data old n fresh width).prefixBytes.length = extent fresh.length (work old fresh.length n) ∧
    (advise data old n fresh width).skip = extent old (work old fresh.length n) := by
  simp [advise,tiles,consecutive,LZ.schedule_sum]

theorem limited (data : Array UInt8) {old : Nat} (n : Nat) {fresh : Bits}
    (width : Nat) (eq : fresh.length = old) (bound : old ≤ 14) :
    (advise data old n fresh width).prefixBytes.length ≤ 2 ∧
    (advise data old n fresh width).skip ≤ 2 := by
  rw [(sizes ..).1,(sizes ..).2,eq,work_same]
  omega

end RCompress.Wire.FirstPad
