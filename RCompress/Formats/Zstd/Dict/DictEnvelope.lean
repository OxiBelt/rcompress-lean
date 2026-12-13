import RCompress.Formats.Zstd.Dict.DictId
import RCompress.Formats.Zstd.StreamSeries

namespace RCompress.Zstd.Dict
open Wire

/-- Supply one private dictionary, including ID zero for raw content. -/
def policy (d : Dictionary) (r : WindowRule) : Policy :=
  {http with rule := r, dictionary := fun _ => some d}

theorem select (d : Dictionary) (r : WindowRule) :
    chooseDictionary (policy d r) d.id = some d := by
  simp [chooseDictionary,permittedId,policy,http]

def suffix (hashed : Bool) (xs : Bytes) : Bytes :=
  if hashed then little 4 (XXH.checksum xs) else []

def checksum (hashed : Bool) (xs : Bytes) :=
  if hashed then some (XXH.checksum xs) else none

theorem trailer (hashed : Bool) (xs : Bytes) :
    Trailer hashed (checksum hashed xs) (suffix hashed xs) ∧
    Check xs hashed (checksum hashed xs) := by
  cases hashed
  · exact ⟨rfl,.inl ⟨rfl,rfl⟩⟩
  · exact ⟨leField_iff.mpr ⟨UInt32.toNat_lt _,rfl⟩,.inr ⟨rfl,_,XXH.digest_iff.mpr rfl,rfl⟩⟩

def body (blocks : List Block) := blocks.flatMap Block.bytes

def frame (id : Nat) (blocks : List Block) (hashed : Bool) (xs : Bytes) :=
  (frameHeader id hashed).bytes ++ body blocks ++ suffix hashed xs

variable {d : Dictionary} {p : Policy} {r : WindowRule} {last : Tracks} {xs : Bytes}
  {blocks : List Block}

theorem framed (small : d.id < 2^32) (supply : chooseDictionary p d.id = some d)
    (large : 131072 ≤ p.maxWindow) (legal : BlockStream 131072 blocks (body blocks))
    (valid : Decoded ⟨131072,d.content,p.rule⟩ d.tracks [] blocks xs last) (hashed : Bool) :
    Stream p (frame d.id blocks hashed xs) xs := by
  let h := Header.mk 131072 d.id none hashed
  have header : HeaderSpec h (frameHeader d.id hashed).bytes :=
    header_shape.mpr ⟨_,header_ok small hashed,(meaning ..).symm,rfl⟩
  obtain ⟨written,closed⟩ := trailer hashed xs
  have syntaxOK := FrameSpec.standard header legal written
  have decoded := FrameOutput.standard (p := p) (h := h) (cs := checksum hashed xs)
    (d := d) large supply valid (.inl rfl) closed
  refine ⟨List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le (by decide) syntaxOK.progress),
    [.standard h blocks (checksum hashed xs)],?_,?_⟩
  · simpa only [frame,List.append_nil] using Series.cons syntaxOK Series.empty
  · simpa only [List.append_nil] using Joined.cons decoded Joined.nil

theorem lengthOf (id : Nat) (blocks : List Block) (hash : Bool) (xs : Bytes) :
    (frame id blocks hash xs).length =
      6+price id+(body blocks).length+4*hash.toNat := by
  rw [frame,List.length_append,List.length_append,overhead]
  cases hash <;> simp [suffix]

def lastBlock (payload : Bytes) : Block := ⟨true,2,payload.length,payload⟩

theorem single {raw : Bytes} (small : d.id < 2^32) (fits : raw.length ≤ 131072)
    (valid : Part ⟨131072,d.content,r⟩ d.tracks [] (lastBlock raw) xs last) (hashed : Bool) :
    Stream (policy d r) (frame d.id [lastBlock raw] hashed xs) xs := by
  have allowed : (lastBlock raw).Valid 131072 := ⟨by exact (by decide : 2 < 3),fits,rfl,fits⟩
  have wire : BlockStream 131072 [lastBlock raw] (body [lastBlock raw]) := by
    rw [body,List.flatMap_singleton]
    exact .last (Block.shape_iff.mpr ⟨allowed,rfl⟩) rfl
  apply framed (last := last) small (select d r) (by change 131072 ≤ httpMax;decide) wire _ hashed
  simpa only [List.append_nil,policy] using Decoded.cons valid (Decoded.nil ..)

end RCompress.Zstd.Dict
