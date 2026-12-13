import RCompress.Formats.Deflate.RepackOne

namespace RCompress.Deflate.Repack
open Wire LZ Context Inspect

theorem reuseZ (refill k level : Nat) (bs : Bytes) :
    toZlib refill k level bs = withZlib refill k level bs := by
  apply Option.ext
  intro target
  rw [z_iff]
  constructor
  · intro hit
    obtain ⟨⟨h,r⟩,openH,rest⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨valid,rfl⟩ := Gzip.read_iff.mp openH
    dsimp only at rest
    obtain ⟨⟨ts,v⟩,got,reply⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨shape,xs,raw,le,rfl⟩ := check_iff.mp got
    dsimp only at reply
    split at reply
    next right =>
      cases reply
      refine ⟨_,_,_,_,valid,le,raw,shape,?_,rfl⟩
      rw [List.append_assoc,← right,concat]
    next => contradiction
  · rintro ⟨h,xs,body,ts,valid,le,raw,shape,rfl,rfl⟩
    have lc : (trailer (data xs)).length = 8 := by simp [trailer]
    have e := cut lc body
    have key := (Gzip.read_iff (xs := h.bytes++(body++trailer (data xs)))).mpr
      ⟨valid,rfl⟩
    have ok := (check_iff (refill := refill)).mpr ⟨shape,xs,raw,le,rfl⟩
    rw [toZlib,List.append_assoc,key]
    simp only [Option.bind_eq_bind,Option.bind_some,e,ok,↓reduceIte]

theorem reuseG (supplied : Option Bytes) (refill k : Nat) (bs : Bytes) :
    toGzip supplied refill k bs = withGzip supplied refill k bs := by
  apply Option.ext
  intro target
  rw [g_iff]
  constructor
  · intro hit
    obtain ⟨⟨h,r⟩,opened,rest⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨valid,rfl⟩ := Zlib.Header.read_iff.mp opened
    dsimp only at rest
    obtain ⟨⟨dict,body⟩,head,next⟩ := Option.bind_eq_some_iff.mp rest
    obtain ⟨_,a,rfl⟩ := Zlib.seed_iff.mp head
    obtain ⟨present,rfl,rfl⟩ := seed_iff.mp a
    dsimp only at next
    obtain ⟨⟨ts,v⟩,got,reply⟩ := Option.bind_eq_some_iff.mp next
    obtain ⟨shape,xs,raw,le,rfl⟩ := check_iff.mp got
    dsimp only at reply
    split at reply
    next good =>
      cases reply
      refine ⟨_,_,_,valid,present,le,raw,(detach shape raw).mpr good.2,?_,rfl⟩
      rw [bodyFor,← good.1,List.append_assoc,List.append_assoc,concat]
    next => contradiction
  · rintro ⟨h,xs,body,valid,present,le,raw,bare,rfl,rfl⟩
    obtain ⟨ts,shape,_⟩ := Context.split.mp raw
    let dict := preset supplied h.preset
    have reader (r : Bytes) :=
      (Zlib.seed_iff (supplied := supplied) (flag := h.preset) (dict := dict.getD [])
        (xs := Zlib.dictID dict++r) (rest := r)).mpr
        ⟨_,seed_iff.mpr ⟨present,rfl,rfl⟩,rfl⟩
    have paid := (check_iff (refill := refill)).mpr ⟨shape,xs,raw,le,rfl⟩
    have split := cut (big_length 4 (data xs).adler) body
    have free := (detach shape raw).mp bare
    simp only [dict] at reader
    simp [toGzip,bodyFor,Zlib.Header.read_bytes valid,reader,split,paid,free]

end RCompress.Deflate.Repack
