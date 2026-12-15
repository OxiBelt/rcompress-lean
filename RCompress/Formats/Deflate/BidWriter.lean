import RCompress.Cost.BidCharge
import RCompress.Formats.Deflate.Descriptions

namespace RCompress.Deflate.BidBook
open LZ Wire RCompress.Deflate.Dynamic

def raw (c : Describe.Coder) (ts : List Token) :=
  (Describe.emitTo c (learn ts) true {} ts).finish

def charge (c : Describe.Coder) (b : Books) (ts : List Token) :=
  (c.encode b).length + bits b ts

def hybrid (c : Describe.Coder) (ts : List Token) :=
  if charge c (learn ts) ts < charge c (Training.train ts) ts then raw c ts
  else Describe.raw c ts

variable {ts : List Token} {h out : Bytes}

theorem result (c : Describe.Coder) (valid : Expands limits h ts out) :
    Stream .complete 32768 h out (raw c ts) ∧
      (raw c ts).length = (charge c (learn ts) ts + 10)/8 := by
  let b := learn ts
  obtain ⟨safe,eq⟩ := Training.append_eq 64 (Describe.fields c b true) Writer.initial (trained valid)
  have bodyOk := (body_encoding (bs := body b.ll b.dd ts)).mpr ⟨trained valid,rfl⟩
  have spec : Block .complete 32768 0 h true out
      (Describe.fields c b true ++ body b.ll b.dd ts) :=
    .dynamic (c.ok _ (counts ts) (legal ts)) ⟨ts,bodyOk,valid⟩
  have emit : raw c ts = pack (Describe.fields c b true ++ body b.ll b.dd ts) := by
    rw [raw,Describe.emitTo,Writer.finish_eq safe,eq];rfl
  rw [emit]
  refine ⟨(StreamBits.last spec).pack,?_⟩
  rw [pack_length,charge,exact]
  simp only [Describe.fields,List.length_append,List.length_cons,b]
  omega

theorem best (c : Describe.Coder) (valid : Expands limits h ts out) :
    Stream .complete 32768 h out (hybrid c ts) ∧
      (hybrid c ts).length = min (raw c ts).length (Describe.raw c ts).length := by
  obtain ⟨ok,fee⟩ := result c valid
  have old : (Describe.raw c ts).length = (charge c (Training.train ts) ts+10)/8 := by
    rw [Describe.size c valid,charge,exact]
  rw [hybrid]
  split
  · exact ⟨ok,by rw [fee,old];omega⟩
  · exact ⟨Describe.raw_ok _ valid,by rw [fee,old];omega⟩

end RCompress.Deflate.BidBook
