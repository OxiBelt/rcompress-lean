import RCompress.Formats.Zlib.Preset.AmbiguityCases

namespace RCompress.Zlib.Preset
open Wire LZ

namespace Catalogue
open Signature

variable {x y body d e src : Bytes} {m : Header} {w k : Nat} {ds : List Bytes}

theorem aligned (a : Payload w k d body x) (b : Payload w k e body y) :
    x.length = y.length ∧ Adler.digest x = Adler.digest y ∧
      ∃ raw ts, Deflate.Context.Spells .complete raw ts ∧
      Expands (Deflate.Fused.policy w) d ts x ∧ Expands (Deflate.Fused.policy w) e ts y ∧
      (x = y ↔ Credit.pack ts d = Credit.pack ts e) := by
  obtain ⟨_,r,rfl,raw⟩ := a
  obtain ⟨_,r',eq,other⟩ := b
  have len := congrArg List.length eq
  simp only [List.length_append,big_length] at len
  obtain ⟨rfl,same⟩ := List.append_inj eq (by omega)
  have trailer := (readBig_emit (n := 4) (Adler.digest_bound x) []).symm
  rw [same,readBig_emit (Adler.digest_bound y)] at trailer
  obtain ⟨ts,parsed,exp⟩ := Deflate.Context.split.mp raw
  have next := parsed.output.mp other
  have first := (Credit.possible.mp ⟨_,exp⟩).2.1
  have second := (Credit.possible.mp ⟨_,next⟩).2.1
  exact ⟨(Credit.count exp).symm.trans (Credit.count next),
    (Prod.mk.inj (Option.some.inj trailer)).1,_,ts,parsed,exp,next,
    (Credit.iff_same exp next).trans (Credit.sameKeys first second).symm⟩

theorem coincident (valid : m.Valid) (on : m.preset) {i : Nat} (fits : i < 2^32)
    (a : Allowed ds k (word m i body) x) (b : Allowed ds k (word m i body) y) :
    x.length = y.length ∧ Adler.digest x = Adler.digest y := by
  obtain ⟨_,_,_,u⟩ := (selection valid on fits).mp a
  obtain ⟨_,_,_,v⟩ := (selection valid on fits).mp b
  have both := aligned u v
  exact ⟨both.1,both.2.1⟩

end Catalogue

end RCompress.Zlib.Preset
