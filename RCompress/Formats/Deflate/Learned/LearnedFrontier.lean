import RCompress.Formats.Deflate.Learned.LearnedSweep

namespace RCompress.Deflate.Learned
open LZ Wave Wave.Joint Wire

/-- A final dynamic block with this particular transmitted header.
    Ignore the contents, but not the extent, of its terminal alignment. -/
def Spelling (b : Model) (h out bytes : Bytes) (ts : List Token) (bits : Nat) :=
  ∃ data pad, BodySpec b.books.ll b.books.dd ts data ∧ Expands limits h ts out ∧
    bits = 3+b.fields.length+data.length ∧ pad.length < 8 ∧
    unpack bytes = (true :: false :: true :: (b.fields ++ data)) ++ pad

variable {b : Model} {h out bytes : Bytes} {ts : List Token} {bits : Nat}

theorem Spelling.legal (ok : Spelling b h out bytes ts bits) :
    Expands limits h ts out ∧ b.Supported ts := by
  obtain ⟨data,_,valid,source,_⟩ := ok
  exact ⟨source,(body_encoding.mp valid).1⟩

theorem Spelling.size (ok : Spelling b h out bytes ts bits) :
    bits = b.bitCount ts ∧ bytes.length = (bits+7)/8 := by
  obtain ⟨data,pad,valid,_,amount,short,wire⟩ := ok
  have len := congrArg List.length wire
  simp only [unpack_length,List.length_append,List.length_cons] at len
  obtain ⟨_,rfl⟩ := body_encoding.mp valid
  exact ⟨amount.trans (b.bits ts).symm,by omega⟩

theorem Spelling.stream (ok : Spelling b h out bytes ts bits) :
    Deflate.Stream .complete 32768 h out bytes := by
  obtain ⟨data,pad,valid,source,_,short,wire⟩ := ok
  exact ⟨_,pad,.last (.dynamic b.valid ⟨ts,valid,source⟩),short,wire⟩

theorem Spelling.decode (ok : Spelling b h out bytes ts bits)
    {k : Nat} (fit : out.length ≤ k) (suffix : Bytes) :
    readStream .complete 32768 h k (bytes++suffix) = some (out,suffix) :=
  stream_iff.mpr ⟨fit,_,ok.stream,rfl⟩

theorem emit (legal : Expands limits h ts out) (ok : b.Supported ts) :
    Spelling b h out (b.raw ts) ts (b.bitCount ts) := by
  rw [Model.packed ok]
  refine ⟨b.payload ts,List.replicate (padding (b.encode true ts).length) false,
    body_encoding.mpr ⟨ok,rfl⟩,legal,b.bits ts,?_,?_⟩
  · rw [List.length_replicate];exact Nat.mod_lt _ (by decide)
  · rw [unpack_pack];rfl

theorem witness {r : Request} {route : Domain} {xs : List Entry} {x : Entry}
    (sound : Sound route limits r.history r.source) (wide : 0 < r.width)
    (ok : Final b r route xs) (hit : x ∈ xs) :
    Spelling b r.history r.source (b.raw x.tokens) x.tokens x.price.1 := by
  obtain ⟨valid,book,price⟩ := projection sound wide ok hit
  rw [price]
  exact emit valid book

end RCompress.Deflate.Learned
