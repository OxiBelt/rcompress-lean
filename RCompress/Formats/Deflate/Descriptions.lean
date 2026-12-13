import RCompress.Formats.Deflate.Quote
import RCompress.Formats.Deflate.TrainedFrames

namespace RCompress.Deflate.Describe
open RCompress.Deflate.Dynamic Training Wire LZ

structure Coder where
  encode : Books → Bits
  ok : ∀ b, CountsOK b → Legal .complete b.literals b.distances →
    HeaderSpec .complete b (encode b)

def baseline : Coder where
  encode := Training.header
  ok := by
    intro b count good
    obtain ⟨bs,hit,spec⟩ := write_exists count good
    rwa [Training.header,hit,Option.getD_some]

def standard : Coder where
  encode b := (send .complete b menu).getD []
  ok := by
    intro b count legal
    obtain ⟨z,hit,spec,_⟩ := exists_best count legal
    rwa [send,hit,Option.map_some,Option.getD_some]

theorem unchanged (b : Books) (count : CountsOK b) (legal : Legal .complete b.literals b.distances) :
    (standard.encode b).length = (baseline.encode b).length := by
  obtain ⟨z,hit,_,size⟩ := exists_best count legal
  obtain ⟨bs,old,_⟩ := write_exists count legal
  simp [standard,baseline,send,hit,Training.header,old]
  exact (Option.some.inj ((congrArg (Option.map List.length) old).symm.trans size :
    some bs.length = some z.bits.length)).symm

def fields (c : Coder) (b : Books) (last : Bool) := last :: false :: true :: c.encode b

def emitTo (c : Coder) (b : Books) (last : Bool) (s : Writer) (ts : List Token) :=
  Training.append 64 s b (fields c b last) ts

def raw (c : Coder) (ts : List Token) := (emitTo c (train ts) true {} ts).finish

variable {h xs : Bytes} {ts : List Token}

theorem raw_eq (c : Coder) (valid : Expands limits h ts xs) :
    raw c ts = pack (fields c (train ts) true ++ body (train ts).ll (train ts).dd ts) := by
  obtain ⟨safe,eq⟩ := Training.append_eq 64 (fields c (train ts) true) Writer.initial (trained valid)
  rw [raw,emitTo,Writer.finish_eq safe,eq]
  rfl

theorem raw_ok (c : Coder) (valid : Expands limits h ts xs) :
    Stream .complete 32768 h xs (raw c ts) := by
  rw [raw_eq c valid]
  have spec : Block .complete 32768 0 h true xs
      (fields c (train ts) true ++ body (train ts).ll (train ts).dd ts) :=
    .dynamic (c.ok _ (counts ts) (legal ts))
      ⟨ts,body_encoding.mpr ⟨trained valid,rfl⟩,valid⟩
  exact (StreamBits.last spec).pack

theorem size (c : Coder) (valid : Expands limits h ts xs) :
    (raw c ts).length =
      ((c.encode (train ts)).length + (body (train ts).ll (train ts).dd ts).length + 10)/8 := by
  rw [raw_eq c valid,pack_length]
  simp only [fields,List.length_append,List.length_cons]
  omega

theorem same_size (valid : Expands limits h ts xs) :
    (raw standard ts).length = (Training.raw ts).length := by
  rw [size standard valid,Training.raw_size valid,unchanged _ (counts _) (legal _)]
  rfl

end RCompress.Deflate.Describe
