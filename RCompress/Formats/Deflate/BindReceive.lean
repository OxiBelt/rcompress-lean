import RCompress.Formats.Deflate.BindIssue

namespace RCompress.Deflate.Bind
open Wire LZ Context Inspect

def peel (refill : Nat) (bs : Bytes) : Option (Option Nat × List Token) := do
  let (h,r) ← Zlib.Header.read bs
  let (ident,r) ← if h.preset then (readBig 4 r).map fun (i,t) => (some i,t) else some (none,r)
  let (raw,_) := Repack.reserve 4 r
  let ts ← Repack.tokens refill raw
  return (ident,ts)

def receive (refill k : Nat) (b : Bundle) : Option Bytes := do
  let (id,ts) ← peel refill b.wire
  if (Credit.bill ts).seed > 32768 then none else
    if b.side.length = (Credit.indices ts).length then
      let dict := chooseDict ts b.side
      if dict.isSome = id.isSome then Zlib.decode dict k b.wire else none
    else none

variable {supplied : Option Bytes} {refill k : Nat} {bs xs : Bytes} {s : View}

theorem exposed {dict : Option Bytes} {h : Zlib.Header} {raw : Bytes}
    {ts : List Token} {v : Data}
    (valid : h.Valid) (same : h.preset = dict.isSome) (form : Spells .complete raw ts)
    (refill : Nat) :
    peel refill (bodyFor h dict v raw) = some (dict.map Adler.digest,ts) := by
  have token := (Repack.tokens_iff (refill := refill)).mpr form
  have ending := Repack.cut (big_length 4 v.adler) raw
  cases dict with
  | none =>
    simp [peel,bodyFor,same,preset,Zlib.dictID,Zlib.Header.read_bytes valid,ending,token]
  | some history =>
    simp [peel,bodyFor,same,preset,Zlib.dictID,Zlib.Header.read_bytes valid,
      Adler.checksum_eq,readBig_emit (n := 4) (Adler.digest_bound history),ending,token]

theorem Source.readback (a : Source supplied k bs s xs) (refill : Nat) :
    peel refill s.issue.wire = some (s.newDict.map Adler.digest,s.tokens) :=
  exposed (v := s.info) a.ready.1 rfl a.parsed refill

theorem Source.delivered (a : Source supplied k bs s xs) (refill cap : Nat) :
    receive refill cap s.issue = some xs ↔ xs.length ≤ cap := by
  have le := a.small
  have ready := a.measured.1
  have eq : chooseDict s.tokens s.issue.side = s.newDict := rfl
  simp only [receive,a.readback,Option.bind_eq_bind,Option.bind_some,ready,eq,
    Nat.not_lt_of_ge le,Option.isSome_map,↓reduceIte,Zlib.decode_iff,and_iff_left a.sends]

theorem roundtrip {bundle : Bundle} (sent : send supplied refill k bs = some bundle)
    (width : Nat) : ∃ xs, Zlib.decode supplied k bs = some xs ∧
      receive width k bundle = some xs ∧ ∀ cap, receive width cap bundle = some xs ↔ xs.length ≤ cap := by
  obtain ⟨s,hit,rfl⟩ := Option.map_eq_some_iff.mp sent
  obtain ⟨xs,a⟩ := read_iff.mp hit
  exact ⟨_,Zlib.decode_iff.mpr ⟨a.length,a.original⟩,(a.delivered width k).mpr a.length,
    a.delivered width⟩

end RCompress.Deflate.Bind
