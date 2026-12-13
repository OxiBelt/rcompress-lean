import RCompress.Formats.Deflate.RepackFuse

namespace RCompress.Deflate.Bind
open Wire LZ Context Inspect

/-- A fully validated input, with its active dictionary and parsed
    tokens. Its raw body is the exact original byte sequence. -/
structure View where
  header : Zlib.Header
  history : Bytes
  raw : Bytes
  tokens : List Token
  info : Data

def read (supplied : Option Bytes) (refill k : Nat) (bs : Bytes) : Option View := do
  let (head,r) ← Zlib.Header.read bs
  let (dict,r) ← Zlib.readSeed supplied head.preset r
  let (raw,t) := Repack.reserve 4 r
  let (ts,v) ← Repack.check refill head.window dict k raw
  if t = big 4 v.adler then some ⟨head,dict,raw,ts,v⟩ else none

variable {supplied : Option Bytes} {refill k : Nat} {bs xs : Bytes}
    {s : View}

/-- The same parse and supplied dictionary are required at the input.
    Rebinding takes place only after this check. -/
structure Source (supplied : Option Bytes) (k : Nat) (bs : Bytes) (s : View) (xs : Bytes) : Prop where
  valid : s.header.Valid
  suppliedOK : s.header.preset → supplied.isSome
  active : s.history = (preset supplied s.header.preset).getD []
  grammar : Stream .complete s.header.window s.history xs s.raw
  parsed : Spells .complete s.raw s.tokens
  length : xs.length ≤ k
  values : s.info = data xs
  exact : bs = bodyFor s.header supplied s.info s.raw

theorem read_iff : read supplied refill k bs = some s ↔ ∃ xs, Source supplied k bs s xs := by
  constructor
  · intro hit
    obtain ⟨⟨head,r⟩,opened,rest⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨valid,rfl⟩ := Zlib.Header.read_iff.mp opened
    dsimp only at rest
    obtain ⟨⟨dict,body⟩,header,next⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_,field,rfl⟩ := Zlib.seed_iff.mp header
    obtain ⟨present,rfl,rfl⟩ := seed_iff.mp field
    dsimp only at next
    obtain ⟨⟨ts,v⟩,got,reply⟩ := Option.bind_eq_some_iff.mp next
    obtain ⟨shape,xs,raw,le,rfl⟩ := Repack.check_iff.mp got
    dsimp only at reply
    split at reply
    next good =>
      cases reply
      refine ⟨xs,valid,present,rfl,raw,shape,le,rfl,?_⟩
      simp only [bodyFor,List.append_assoc,← good,Repack.concat]
    next => contradiction
  · rintro ⟨xs,valid,present,active,raw,shape,le,values,rfl⟩
    let dict := preset supplied s.header.preset
    have reader (r : Bytes) :=
      (Zlib.seed_iff (supplied := supplied) (flag := s.header.preset) (dict := s.history)
        (xs := Zlib.dictID dict++r) (rest := r)).mpr
        ⟨_,seed_iff.mpr ⟨present,active,rfl⟩,rfl⟩
    have ok := (Repack.check_iff (refill := refill)).mpr ⟨shape,xs,raw,le,values.symm⟩
    have split := Repack.cut (big_length 4 s.info.adler) s.raw
    simp only [dict] at reader
    simp [read,bodyFor,Zlib.Header.read_bytes valid,reader,split,ok]

end RCompress.Deflate.Bind
