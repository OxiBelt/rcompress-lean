import RCompress.Formats.Deflate.ThinValues

namespace RCompress.Deflate.Bind
open LZ Adler.Recover

variable {supplied : Option Bytes} {refill k : Nat} {bs xs : Bytes} {s : View}

theorem Source.rebuild (ok : Source supplied k bs s xs) :
    restoreDict (s.newDict.map Adler.digest) s.tokens s.thin.side = s.newDict := by
  have e := recover (Credit.unique s.tokens) ok.range (sparse s)
  rw [ok.measured.2.1] at e
  rw [View.thin,restoreDict]
  cases eq : s.newDict with
  | none => rfl
  | some h =>
    rw [eq] at e
    exact congrArg some e

theorem Source.unpack (ok : Source supplied k bs s xs) (width cap : Nat) :
    decodeThin width cap s.thin = some xs ↔ xs.length ≤ cap := by
  have intro : peel width s.thin.wire = some (s.newDict.map Adler.digest,s.tokens) :=
    ok.readback width
  have len : s.thin.side.length = (keep (Credit.indices s.tokens)).length := by
    change (subsetBytes _ _).length = _
    simp [subsetBytes,Credit.collect,keysFor]
  simp only [decodeThin,intro,Option.bind_eq_bind,Option.bind_some,ok.small,len,and_self,↓reduceIte,
    ok.rebuild,Zlib.decode_iff]
  exact and_iff_left ok.sends

theorem thinRoundtrip {b : Bundle} (sent : trim supplied refill k bs = some b)
    (width : Nat) : ∃ xs, Zlib.decode supplied k bs = some xs ∧
      decodeThin width k b = some xs ∧
      ∀ cap, decodeThin width cap b = some xs ↔ xs.length ≤ cap := by
  obtain ⟨s,hit,rfl⟩ := Option.map_eq_some_iff.mp sent
  obtain ⟨xs,ok⟩ := read_iff.mp hit
  exact ⟨_,Zlib.decode_iff.mpr ⟨ok.length,ok.original⟩,
    (ok.unpack width k).mpr ok.length,ok.unpack width⟩

theorem exactAdmission :
    (∃ b, trim supplied refill k bs = some b) ↔
      ∃ xs, Zlib.decode supplied k bs = some xs := by
  rw [← available (refill := refill)]
  cases eq : read supplied refill k bs <;> simp [trim,eq]

end RCompress.Deflate.Bind
