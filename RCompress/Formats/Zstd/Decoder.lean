import RCompress.Formats.Zstd.History
import RCompress.Formats.Zstd.Dictionary
import RCompress.Formats.Zstd.Checksum
import RCompress.Formats.Zstd.PlainEncode

namespace RCompress.Zstd

/-- Out-of-band dictionary resolution. Key zero may identify an
    application-supplied default. An absent zero entry means no dictionary.
    Public registration is a separate caller-supplied fact. -/
structure Policy where
  maxWindow : Nat
  rule : WindowRule := .rfc
  dictionary : Nat → Option Dictionary := fun _ => none
  publicUse : Bool := false
  registered : Nat → Bool := fun _ => false

def http : Policy := { maxWindow := httpMax }

def permittedId (p : Policy) (id : Nat) :=
  !p.publicUse || id == 0 || (32767 < id && id < 2^31) || p.registered id

def chooseDictionary (p : Policy) (id : Nat) : Option Dictionary := do
  if permittedId p id then
    match p.dictionary id with
    | none => if id = 0 then some emptyDictionary else none
    | some dict => if id = 0 ∨ id = dict.id then some dict else none
  else none

def context (p : Policy) (h : Header) (d : Dictionary) : Context :=
  ⟨h.window,d.content,p.rule⟩

def Check (out : Bytes) (flag : Bool) (field : Option Nat) :=
  (flag = false ∧ field = none) ∨
  (flag = true ∧ ∃ v, XXH.Digest out v ∧ field = some v.toUInt32.toNat)

def check (out : Bytes) (flag : Bool) (field : Option Nat) :=
  if flag then field == some (XXH.checksum out) else field == none

theorem check_iff {out : Bytes} {flag : Bool} {value : Option Nat} :
    check out flag value = true ↔ Check out flag value := by
  cases flag <;> simp [check,Check,XXH.digest_iff,XXH.checksum]

inductive FrameOutput (p : Policy) : Frame → Bytes → Prop where
  | skip (tag payload) : FrameOutput p (.skip tag payload) []
  | standard {h : Header} {bs cs d out last} :
    h.window ≤ p.maxWindow → chooseDictionary p h.dictionary = some d →
    Decoded (context p h d) d.tracks [] bs out last →
    lengthOK h.content out.length → Check out h.checksum cs →
    FrameOutput p (.standard h bs cs) out

def decodeFrame (p : Policy) (k : Nat) : Frame → Option Bytes
  | .skip .. => some []
  | .standard h bs cs => do
    if h.window ≤ p.maxWindow then
      let d ← chooseDictionary p h.dictionary
      let (out,_) ← boundedBlocks (context p h d) d.tracks [] k bs
      if lengthOK h.content out.length ∧ check out h.checksum cs then some out else none
    else none

theorem frame_exact (p : Policy) : Bounded (decodeFrame p) (FrameOutput p) := by
  intro k f out
  constructor
  · intro run
    cases f with
    | skip => cases run; exact ⟨.skip .., Nat.zero_le _⟩
    | standard h bs cs =>
      rw [decodeFrame] at run
      simp only [bounded_blocks_eq] at run
      split at run
      next win =>
        obtain ⟨d,dict,next⟩ := Option.bind_eq_some_iff.mp run
        obtain ⟨⟨ys,last⟩,exe,done⟩ := Option.bind_eq_some_iff.mp next
        obtain ⟨result,size⟩ := blocks_exact.mp exe
        dsimp only at done
        split at done
        next valid =>
          cases done
          exact ⟨.standard win dict result valid.1 (check_iff.mp valid.2),size⟩
        next => contradiction
      next => contradiction
  · rintro ⟨spec,le⟩
    cases spec with
    | skip => rfl
    | standard win dict result len sum =>
      have replay := blocks_exact.mpr ⟨result,le⟩
      simp [decodeFrame,bounded_blocks_eq,win,dict,replay,len,check_iff.mpr sum]

def Stream (p : Policy) (xs out : Bytes) : Prop :=
  xs ≠ [] ∧ ∃ fs, Series fs xs ∧ Joined (FrameOutput p) fs out

def decode (p : Policy) (k : Nat) (xs : Bytes) : Option Bytes := do
  if xs = [] then none else
    let fs ← readSeries (xs.length / 8) xs
    concatenate (decodeFrame p) k fs

theorem decode_iff (p : Policy) : Bounded (decode p) (Stream p) := by
  intro k xs out
  by_cases e : xs = []
  · simp [Stream,decode,e]
  · have cat := concatenate_exact (frame_exact p)
    unfold Bounded at cat
    simp only [decode,e,↓reduceIte,Option.bind_eq_bind,Option.bind_eq_some_iff,
      series_iff,cat,Stream]
    grind

theorem stream_join {p : Policy} {a b x y : Bytes} (one : Stream p a x) (two : Stream p b y) :
    Stream p (a ++ b) (x ++ y) := by
  obtain ⟨ne,fs,left,l⟩ := one
  obtain ⟨_,gs,right,r⟩ := two
  refine ⟨by simp [ne],fs ++ gs,?_,?_⟩
  · clear ne l
    induction left with
    | empty => simpa using right
    | cons h _ ih =>
      rw [List.cons_append,List.append_assoc]
      exact .cons h ih
  · clear ne left
    induction l with
    | nil => simpa using r
    | cons h _ ih =>
      rw [List.cons_append,List.append_assoc]
      exact .cons h ih

theorem plain_blocks {bs out data} (wire : BlockStream 131072 bs data) (plain : Joined Plain bs out)
    (history : Bytes) (s : Tracks) : Decoded ⟨131072,[],.rfc⟩ s history bs out s := by
  have size {b : Block} {xs : Bytes} (v : Block.Valid 131072 b) (e : Plain b xs) :
      xs.length ≤ blockLimit 131072 := by
    cases e with
    | raw => exact v.2.1
    | rle => rw [List.length_replicate]; exact v.2.1
  induction wire generalizing history out with
  | last head _ =>
    cases plain with
    | cons first tail =>
      cases tail
      exact .cons (.raw first (size (Block.shape_iff.mp head).1 first)) (.nil _ _)
  | more head _ _ ih =>
    cases plain with
    | cons first tail =>
      exact .cons (.raw first (size (Block.shape_iff.mp head).1 first)) (ih tail _)

theorem encodePlain_http (xs : Bytes) : Stream http (encodePlain xs) xs := by
  obtain ⟨bs,blocks,body⟩ := chunks_valid xs
  have head : HeaderSpec ⟨131072,0,none,false⟩ plainHeader.bytes :=
    header_shape.mpr ⟨_,plain_header_valid,plain_header_meaning.symm,rfl⟩
  have syntaxOk := FrameSpec.standard head blocks (checksum := none) (tr := []) (by rfl)
  rw [List.append_nil] at syntaxOk
  have sem := FrameOutput.standard (p := http) (h := ⟨131072,0,none,false⟩)
    (d := emptyDictionary) (cs := none) (by decide) rfl (plain_blocks blocks body [] noTracks)
    (.inl rfl) (.inl ⟨rfl,rfl⟩)
  refine ⟨List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le (by decide) syntaxOk.progress),
    [.standard ⟨131072,0,none,false⟩ bs none], ?_, ?_⟩
  · simpa [encodePlain] using Series.cons syntaxOk Series.empty
  · simpa using Joined.cons sem Joined.nil

theorem roundtrip {xs : Bytes} {k : Nat} (le : xs.length ≤ k) :
    decode http k (encodePlain xs) = some xs :=
  (decode_iff http ..).mpr ⟨encodePlain_http xs,le⟩

end RCompress.Zstd
