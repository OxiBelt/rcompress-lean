import RCompress.Formats.Zstd.Dict.DictRequest
import RCompress.Formats.Zstd.XXH.StripeCost

namespace RCompress.Zstd.Dict.Echo
open Wire XXH.Periodic

def hashedBody (id distance n : Nat) (a : Array UInt8) (k : Nat) :=
  (payload standard.tables .store (code n)).map fun bytes =>
    let digest := fast a distance n (budget distance n k)
    (frameHeader id true).bytes ++ body [lastBlock bytes] ++ little 4 digest.toUInt32.toNat

/-- Given an existing dictionary context, emit just the checksummed frame. -/
def checked (id distance n : Nat) (a : Array UInt8) (k : Nat) :=
  if 0 < id ∧ id < 2^32 ∧ 0 < distance ∧ distance < 2^32 ∧ distance ≤ a.size ∧
      8 ≤ a.size ∧ 3 ≤ n ∧ n ≤ 131072 then
    hashedBody id distance n a k
  else none

variable {id distance n k : Nat} {a : Array UInt8} {wire : Bytes}

theorem emits (hd : 0 < distance) (id n : Nat) (a : Array UInt8) (k : Nat) :
    hashedBody id distance n a k =
      transmit id standard.tables .store (code n) true (target a.toList distance n) := by
  simp only [hashedBody,fast_eq hd,transmit,frame,suffix,↓reduceIte,target,XXH.checksum]

theorem issued :
    checked id distance n a k = some wire ↔
      build id distance n a.toList true =
        some ((context id distance a.toList).emit compact,wire) := by
  constructor
  · intro hit
    rw [checked] at hit;split at hit
    next ok =>
      obtain ⟨lo,hi,pos,fit,inside,len,small,large⟩ := ok
      have ready : Ready id distance n a.toList :=
        ⟨lo,hi,pos,fit,by simpa only [Array.length_toList],by simpa only [Array.length_toList],
          small,large⟩
      rw [emits pos] at hit
      simp only [build,pos,ready.inside,small,large,and_self,↓reduceIte,write,legal ready,
        hit,Option.bind_eq_bind,Option.bind_some,Option.pure_def]
    next => contradiction
  · intro hit
    have ok := (admitted ..).mp ⟨_,hit⟩
    obtain ⟨bytes,pay,_⟩ := ready ok.least ok.maximum
    rw [written ok pay true] at hit;cases hit
    simp only [checked,← Array.length_toList (xs := a),ok.low,ok.high,ok.position,ok.field,
      ok.inside,ok.dictionary,ok.least,ok.maximum,and_self,↓reduceIte,emits ok.position,
      transmit,pay,Option.map_some]

theorem exactPackets (ok : checked id distance n a k = some wire) :
    wire.length = overhead id n true ∧
    ∀ r cap packets, List.flatten packets = wire →
      (recover r cap ((context id distance a.toList).emit compact) packets =
        some (target a.toList distance n) ↔ n ≤ cap) :=
  (delivered (issued.mp ok)).2

end RCompress.Zstd.Dict.Echo
