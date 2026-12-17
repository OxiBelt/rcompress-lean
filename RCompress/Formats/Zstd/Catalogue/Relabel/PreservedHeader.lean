

import RCompress.Formats.Zstd.CompactFields

namespace RCompress.Zstd.Catalogue.Relabel

/-- Preserve both size encodings and the frame checksum flag.
    Emit an unused bit of zero at the new header. -/
def retag (h : RawHeader) (id : Nat) : RawHeader :=
  { h with desc := { h.desc with dict := Retarget.idTag id, unused := false }, dict := id }

def rename (h : Header) (id : Nat) : Header := { h with dictionary := id }

theorem meaning (h : RawHeader) (id : Nat) :
    (retag h id).meaning = rename h.meaning id := rfl

theorem fields (h : RawHeader) (id : Nat) :
    (retag h id).desc.unused = false ∧
    (retag h id).desc.windowBytes = h.desc.windowBytes ∧
    (retag h id).desc.sizeBytes = h.desc.sizeBytes ∧
    (retag h id).desc.dictBytes = Retarget.idWidth (Retarget.idTag id) :=
  ⟨rfl,rfl,rfl,rfl⟩

theorem valid {h : RawHeader} {id : Nat} (old : h.Valid) (small : id < 2^32) :
    (retag h id).Valid :=
  ⟨⟨(Retarget.dictionary small).1,old.1.2⟩,old.2.1,(Retarget.dictionary small).2,old.2.2.2⟩

theorem http (h : RawHeader) (id : Nat) :
    httpHeader (retag h id).meaning ↔ httpHeader h.meaning := Iff.rfl

theorem overwrite (h : RawHeader) (i j : Nat) : retag (retag h i) j = retag h j := rfl

end RCompress.Zstd.Catalogue.Relabel
