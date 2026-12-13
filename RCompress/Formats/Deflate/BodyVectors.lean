import RCompress.Formats.Deflate.LiveBody
import RCompress.Formats.Deflate.TrainedWriter

namespace RCompress.Deflate.Live
open Wire LZ

def fixedBody (ts : List Token) :=
  Packed.close 64 (Packed.part 64 {} ts)

def trainedBody (b : Dynamic.Books) (ts : List Token) :=
  (Training.append 64 {} b [] ts).finish

theorem fixedBody_eq {ts : List Token} (ok : Ready fixedLL fixedD ts) :
    fixedBody ts = pack (body fixedLL fixedD ts) := by
  obtain ⟨safe,eq⟩ := Writer.feed_ok (limit := 64) (encode := Packed.token) (xs := ts)
    Writer.initial (fun t m => Packed.token_safe (ok.2 t m))
  have endCode : Packed.endCode.Valid := by rw [Packed.end_eq];exact Reservoir.ofBits_valid _
  obtain ⟨done,word⟩ := Writer.push_ok (w := 64) safe endCode
  rw [fixedBody,Packed.close,Packed.part,Writer.finish_eq done,word,eq,List.append_assoc,
    Packed.flattened ok]
  rfl

theorem trainedBody_eq {b : Dynamic.Books} {ts : List Token} (ok : Ready b.ll b.dd ts) :
    trainedBody b ts = pack (body b.ll b.dd ts) := by
  obtain ⟨safe,eq⟩ := Training.append_eq 64 [] Writer.initial ok
  rw [trainedBody,Writer.finish_eq safe,eq];rfl

theorem body_roundtrip {c : Codes} {ts : List Token} (ok : Ready c.ll c.dd ts)
    (limit : Nat) (tail : Bytes) :
    (bodyMachine c).bulk limit ⟨false,[]⟩ (pack (body c.ll c.dd ts)++tail) = .done ts tail := by
  rw [body_eq]
  refine ⟨_,_,body_encoding.mpr ⟨ok,rfl⟩,?_,unpack_pack_append ..⟩
  rw [List.length_replicate,padding];omega

end RCompress.Deflate.Live
