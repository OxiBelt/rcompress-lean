import RCompress.Formats.Zstd.Decoder

namespace RCompress.Zstd.Dict

def tag (id : Nat) :=
  if id = 0 then 0 else if id < 256 then 1 else if id < 65536 then 2 else 3

def frameHeader (id : Nat) (checksum : Bool) : RawHeader :=
  ⟨⟨tag id,checksum,false,false,0⟩,56,id,0⟩

def price (id : Nat) := (frameHeader id false).desc.dictBytes

theorem header_ok {id : Nat} (limit : id < 2^32) (checksum : Bool) :
    (frameHeader id checksum).Valid := by
  simp only [frameHeader,RawHeader.Valid,Descriptor.Valid,Descriptor.windowBytes,Descriptor.sizeBytes,
    Descriptor.dictBytes,Bool.false_eq_true,↓reduceIte,tag]
  split <;> repeat' first | omega | split | simp only

theorem idMinimum {r : RawHeader} (ok : r.Valid) : price r.dict ≤ r.desc.dictBytes := by
  have room := ok.2.2.1
  unfold price
  simp only [frameHeader,Descriptor.dictBytes,tag] at room ⊢
  grind

theorem meaning (id : Nat) (sum : Bool) :
    (frameHeader id sum).meaning = ⟨131072,id,none,sum⟩ := by
  simp [RawHeader.meaning,frameHeader,Descriptor.sizeBytes,show windowSize 56 = 131072 by decide +kernel]

theorem overhead (id : Nat) (sum : Bool) :
    (frameHeader id sum).bytes.length = 6+price id := by
  simp only [RawHeader.bytes,List.length_append,Wire.little_length]
  change 4+1+1+price id+0 = _
  omega

end RCompress.Zstd.Dict
