import RCompress.Formats.Zlib.Preset.ChecksumGate

namespace RCompress.Zlib.Preset
open Wire LZ

namespace Catalogue
open Signature

namespace Project
open Deflate

/-- Decode the single surviving projection using the unchanged token list. -/
def restore (t : Task) (w k : Nat) (key : Bytes) :=
  Live.expand Tape.splitEngine w (Credit.inflate t.tokens key) k t.tokens

def key (t : Task) (h : Bytes) := Credit.pack t.tokens h

variable {t : Task} {w k : Nat} {h g x y : Bytes}

theorem recover (a : t.Admits w k h x) : restore t w k (key t h) = some x :=
  Live.expand_iff.mpr ⟨Credit.restore a.1,a.2.1⟩

theorem uniqueOutput (a : t.Admits w k h x) (b : t.Admits w k g y) :
    x = y ↔ key t h = key t g := by
  have lo := (Credit.possible.mp ⟨_,a.1⟩).2.1
  have hi := (Credit.possible.mp ⟨_,b.1⟩).2.1
  exact (Credit.iff_same a.1 b.1).trans (Credit.sameKeys lo hi).symm

theorem agrees (a : t.Admits w k h x) (len : (Credit.bill t.tokens).seed ≤ g.length)
    (same : key t h = key t g) : t.Admits w k g x := by
  have raw := (Credit.exactly a.1 g len).mpr same
  exact ⟨LZ.decode_iff.mp raw,a.2⟩

theorem noGuess (a : t.Admits w k h x) (b : t.Admits w k g y)
    (diff : key t h ≠ key t g) :
    Adler.digest x = Adler.digest y ∧ x ≠ y := by
  have fields := a.2.2.symm.trans b.2.2
  have e := (readBig_emit (n := 4) (Adler.digest_bound x) []).symm
  rw [fields,readBig_emit (Adler.digest_bound y)] at e
  exact ⟨(Prod.mk.inj (Option.some.inj e)).1,mt (uniqueOutput a b).mp diff⟩

end Project

end Catalogue

end RCompress.Zlib.Preset
