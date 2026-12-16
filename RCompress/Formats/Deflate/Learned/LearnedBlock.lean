import RCompress.Formats.Deflate.TrainedWriter

namespace RCompress.Deflate.Learned
open LZ RCompress.Wire RCompress.Deflate.Dynamic

/-- Fix the transmitted header. Several headers can describe the same
    data books and can therefore be priced as separate choices. -/
structure Model where
  books : Books
  fields : Bits
  valid : HeaderSpec .complete books fields

def trained (ts : List Token) : Model :=
  ⟨Training.train ts,Training.header (Training.train ts),Training.header_ok ts⟩

def dense : Model := ⟨Dynamic.dense,denseHeader,dense_header⟩

namespace Model

def Supported (b : Model) := Ready b.books.ll b.books.dd

def lead (b : Model) (last : Bool) := last :: false :: true :: b.fields
def payload (b : Model) := body b.books.ll b.books.dd
def encode (b : Model) (last : Bool) (ts : List Token) := b.lead last ++ b.payload ts
def write (b : Model) (last : Bool) (ts : List Token) (s : Writer) :=
  Training.append 64 s b.books (b.lead last) ts
def raw (b : Model) (ts : List Token) := (b.write true ts {}).finish

variable {b : Model} {h out bytes : Bytes} {ts : List Token} {s : Writer}

theorem append (ok : b.Supported ts) (last : Bool) (state : s.Valid) :
    (b.write last ts s).Valid ∧ (b.write last ts s).bits = s.bits ++ b.encode last ts :=
  Training.append_eq 64 _ state ok

theorem bounded (ok : b.Supported ts) (last : Bool) (state : Writer.Limited 64 s) :
    Writer.Limited 64 (b.write last ts s) :=
  Training.append_bound _ (by decide) state ok

theorem block (ok : b.Supported ts) (source : Expands Deflate.limits h ts out)
    (last : Bool) (i : Nat) : Block .complete 32768 i h last out (b.encode last ts) :=
  .dynamic b.valid ⟨ts,body_encoding.mpr ⟨ok,rfl⟩,source⟩

theorem packed (ok : b.Supported ts) : b.raw ts = pack (b.encode true ts) := by
  obtain ⟨valid,eq⟩ := append ok true Writer.initial
  rw [raw,Writer.finish_eq valid,eq]
  rfl

theorem stream (ok : b.Supported ts) (source : Expands Deflate.limits h ts out) :
    Deflate.Stream .complete 32768 h out (b.raw ts) := by
  rw [packed ok]
  exact (StreamBits.last (block ok source true 0)).pack

theorem roundtrip (ok : b.Supported ts) (source : Expands Deflate.limits h ts out)
    {n : Nat} (fit : out.length ≤ n) (suffix : Bytes) :
    readStream .complete 32768 h n (b.raw ts ++ suffix) = some (out,suffix) :=
  stream_iff.mpr ⟨fit,_,stream ok source,rfl⟩

theorem length (ok : b.Supported ts) :
    (b.raw ts).length = (3+b.fields.length+(b.payload ts).length+7)/8 := by
  rw [packed ok,pack_length,encode,List.length_append]
  simp only [lead,List.length_cons];omega

end Model
end RCompress.Deflate.Learned
