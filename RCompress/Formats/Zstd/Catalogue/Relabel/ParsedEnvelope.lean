import RCompress.Formats.Zstd.Catalogue.Relabel.PreservedHeader

namespace RCompress.Zstd.Catalogue.Relabel

open Wire

def peel (bs : Bytes) : Option (RawHeader × Bytes) := do
  let (tag,x) ← cut 4 bs
  if tag ≠ magic then none else
    let (f,x) ← readLittle 1 x
    let d ← Descriptor.read f
    let (wd,x) ← readLittle d.windowBytes x
    let (dict,x) ← readLittle d.dictBytes x
    let (size,rest) ← readLittle d.sizeBytes x
    return (⟨d,wd,dict,size⟩,rest)

theorem peelIff {bs tail : Bytes} {r : RawHeader} :
    peel bs = some (r,tail) ↔ r.Valid ∧ bs = r.bytes ++ tail := by
  constructor
  · intro run
    obtain ⟨⟨tag,x⟩,he,eq⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨_,rfl⟩ := cut_iff.mp he
    by_cases e : tag = magic
    · subst tag
      simp only [ne_eq,not_true_eq_false,↓reduceIte,Option.bind_eq_bind,
        Option.bind_eq_some_iff,Prod.exists,readLittle_iff,Descriptor.read_iff,
        Option.pure_def,Option.some.injEq,Prod.mk.injEq] at eq
      obtain ⟨_,_,⟨_,rfl⟩,d,⟨v,rfl⟩,wd,_,⟨w,rfl⟩,id,_,⟨di,rfl⟩,sz,_,⟨s,rfl⟩,rfl,rfl⟩ := eq
      exact ⟨⟨v,w,di,s⟩,by simp [RawHeader.bytes]⟩
    · simp [e] at eq
  · rintro ⟨ok,rfl⟩
    have tag (xs : Bytes) : cut 4 (magic ++ xs) = some (magic, xs) := cut_iff.mpr ⟨rfl,rfl⟩
    have flag (xs : Bytes) : readLittle 1 (little 1 r.desc.encode ++ xs) = some (r.desc.encode,xs) :=
      readLittle_emit (Descriptor.fits ok.1) xs
    simp [peel,RawHeader.bytes,tag,flag,Descriptor.read_encode ok.1,
      readLittle_emit ok.2.1,readLittle_emit ok.2.2.1,readLittle_emit ok.2.2.2]

theorem headerEq (xs : Bytes) :
    (peel xs).map (fun z => (z.1.meaning,z.2)) = readHeader xs := by
  apply Option.ext
  rintro ⟨h,tail⟩
  rw [Option.map_eq_some_iff,header_iff]
  simp only [Prod.exists,peelIff,header_shape,Prod.mk.injEq]
  grind

end RCompress.Zstd.Catalogue.Relabel
