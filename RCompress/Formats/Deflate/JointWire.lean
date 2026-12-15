import RCompress.Formats.Deflate.FusedParse

namespace RCompress.Deflate.JointFixed
open LZ LZ.Wave Joint Wire

def write (x : Flat.Entry) := Packed.block 64 x.tokens

/-- One final fixed block, retaining the token path and exact
    consumed bit count. Only the final partial byte has padding. -/
def Spelling (h v bytes : Bytes) (ts : List Token) (bits : Nat) :=
  ∃ payload pad, BodySpec fixedLL fixedD ts payload ∧ Expands limits h ts v ∧
    bits = 3+payload.length ∧ pad.length < 8 ∧
    unpack bytes = [true,true,false] ++ payload ++ pad

variable {h v bytes : Bytes} {ts : List Token} {bits : Nat}

theorem grammar : FixedStream h v bytes ↔ ∃ ts bits, Spelling h v bytes ts bits := by
  constructor
  · rintro ⟨data,pad,⟨ts,syntaxOk,legal⟩,short,eq⟩
    exact ⟨ts,_,data,pad,syntaxOk,legal,rfl,short,eq⟩
  · rintro ⟨ts,_,data,pad,syntaxOk,legal,_,short,eq⟩
    exact ⟨data,pad,⟨ts,syntaxOk,legal⟩,short,eq⟩

theorem Spelling.size (ok : Spelling h v bytes ts bits) :
    bits = fixedBits ts ∧ bytes.length = (bits+7)/8 := by
  obtain ⟨data,pad,syntaxOk,_,eq,short,wire⟩ := ok
  have amount := congrArg List.length wire
  rw [unpack_length,List.length_append,List.length_append] at amount
  have tag : [true,true,false].length = 3 := rfl
  rw [tag] at amount
  refine ⟨?_,by omega⟩
  obtain ⟨_,rfl⟩ := body_encoding.mp syntaxOk
  rw [fixed_body_length ts 1] at eq
  unfold fixedBits;omega

theorem encoded (valid : Expands limits h ts v) :
    Spelling h v (Packed.block 64 ts) ts (fixedBits ts) := by
  rw [Packed.equal _ (fixed_ready valid)]
  refine ⟨body fixedLL fixedD ts,
    List.replicate (padding (low 3 3 ++ body fixedLL fixedD ts).length) false,
    body_encoding.mpr ⟨fixed_ready valid,rfl⟩,valid,?_,?_,?_⟩
  · rw [fixedBits,fixed_body_length ts 1];omega
  · rw [List.length_replicate];exact Nat.mod_lt _ (by decide)
  · rw [serializeFixed,unpack_pack];rfl

end RCompress.Deflate.JointFixed

namespace RCompress.Deflate.JointFixed.Request
open LZ LZ.Wave Joint

variable {r : Request} {m : Method} {x : Flat.Entry} {credit : Nat}

theorem spelling (wide : 0 < r.width) (hit : x ∈ r.solutions m) :
    Spelling r.history r.source (write x) x.tokens x.price.1 := by
  obtain ⟨ok,cost⟩ := projection wide hit
  rw [cost];exact encoded ok

theorem wire_size (wide : 0 < r.width) (hit : x ∈ r.solutions m) :
    (write x).length = (x.price.1+7)/8 := (spelling wide hit).size.2

theorem stream (wide : 0 < r.width) (hit : x ∈ r.solutions m) (rule : Dynamic.Rule) :
    Stream rule 32768 r.history r.source (write x) :=
  Packed.wire _ (projection wide hit).1 rule

theorem fixed (wide : 0 < r.width) (hit : x ∈ r.solutions m) (fit : r.source.length ≤ credit) :
    inflateFixed r.history credit (write x) = some r.source :=
  inflateFixed_iff.mpr ⟨fit,grammar.mpr ⟨_,_,spelling wide hit⟩⟩

theorem suffix (wide : 0 < r.width) (hit : x ∈ r.solutions m) (fit : r.source.length ≤ credit)
    (rule : Dynamic.Rule) (more : Bytes) :
    readStream rule 32768 r.history credit (write x++more) = some (r.source,more) :=
  stream_iff.mpr ⟨fit,_,stream wide hit rule,rfl⟩

theorem raw (wide : 0 < r.width) (hit : x ∈ r.solutions m) (fit : r.source.length ≤ credit)
    (empty : r.history = []) :
    inflate credit (write x) = some r.source := by
  have h := stream wide hit .complete
  rw [empty] at h
  exact inflate_iff.mpr ⟨fit,h⟩

theorem input (wide : 0 < r.width) (hit : x ∈ r.solutions m)
    {α : Type} (sink : α → UInt8 → α) (s : α) :
    x.replay sink r.width r.work.cap r.history s = some (r.source.foldl sink s) :=
  x.output sink s ((answer wide m).valid _ hit) (projection wide hit).1

theorem counted (wide : 0 < r.width) (hit : x ∈ r.solutions m) :
    (x.tasks r.width r.work.cap).length = x.price.2 ∧
    Rebase.demand (Shortcut.program r.work.cap x.tokens) ≤ r.work.cap := by
  obtain ⟨_,_,_,program,_,count⟩ := (answer wide m).valid _ hit
  exact ⟨count,program.bounded⟩

end RCompress.Deflate.JointFixed.Request
