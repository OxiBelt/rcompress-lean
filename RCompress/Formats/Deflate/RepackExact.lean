import RCompress.Formats.Deflate.Repack

namespace RCompress.Deflate.Repack
open LZ Context Inspect

variable {refill k level : Nat} {bs target : Bytes} {supplied : Option Bytes}

theorem z_iff :
    withZlib refill k level bs = some target ↔
      ∃ h : Gzip.Header, ∃ out body ts,
        h.Valid ∧ List.length out ≤ k ∧ Stream .complete 32768 [] out body ∧
        Spells .complete body ts ∧ bs = h.bytes ++ body ++ trailer (data out) ∧
        target = zFrame level (data out) body ts := by
  constructor
  · intro result
    obtain ⟨⟨⟨head,d,body⟩,rest⟩,read,more⟩ := Option.bind_eq_some_iff.mp result
    obtain ⟨valid,rfl,xs,raw,le,rfl⟩ := member_iff.mp read
    dsimp only at more
    split at more
    next => contradiction
    next empty =>
      obtain ⟨tokens,got,hit⟩ := Option.bind_eq_some_iff.mp more
      cases hit
      exact ⟨_,_,_,_,valid,le,raw,tokens_iff.mp got,by simp [show rest = [] by grind],rfl⟩
  · rintro ⟨h,xs,body,ts,valid,le,raw,form,rfl,rfl⟩
    have found := (member_iff (refill := refill) (k := k) (tail := [])).mpr
      ⟨valid,(List.append_nil _).symm,_,raw,le,rfl⟩
    rw [withZlib,found]
    simp [(tokens_iff (refill := refill)).mpr form]

theorem g_iff :
    withGzip supplied refill k bs = some target ↔
      ∃ h : Zlib.Header, ∃ out body,
        h.Valid ∧ (h.preset → supplied.isSome) ∧ List.length out ≤ k ∧
        Stream .complete h.window (preset supplied h.preset |>.getD []) out body ∧
        Stream .complete 32768 [] out body ∧ bs = bodyFor h supplied (data out) body ∧
        target = gFrame (data out) body := by
  constructor
  · intro result
    obtain ⟨⟨⟨head,d,body⟩,rest⟩,read,more⟩ := Option.bind_eq_some_iff.mp result
    obtain ⟨valid,seed,rfl,xs,raw,le,rfl⟩ := zlib_iff.mp read
    dsimp only at more
    split at more
    next => contradiction
    next empty =>
      obtain ⟨ts,got,hit⟩ := Option.bind_eq_some_iff.mp more
      split at hit
      next free =>
        cases hit
        exact ⟨_,_,_,valid,seed,le,raw,(detach (tokens_iff.mp got) raw).mpr free,
          by simp [show rest = [] by grind],rfl⟩
      next => contradiction
  · rintro ⟨h,xs,body,valid,seed,le,raw,bare,rfl,rfl⟩
    obtain ⟨ts,form,_⟩ := Context.split.mp raw
    have free := (detach form raw).mp bare
    have found := (zlib_iff (supplied := supplied) (refill := refill) (k := k) (tail := [])).mpr
      ⟨valid,seed,(List.append_nil _).symm,_,raw,le,rfl⟩
    simp [withGzip,found,(tokens_iff (refill := refill)).mpr form,free]

theorem converted_z (ok : withZlib refill k level bs = some target) :
    ∃ xs, Gzip.Member xs bs ∧ Gzip.decode k bs = some xs ∧
      Zlib.decode none k target = some xs := by
  obtain ⟨_,xs,_,_,valid,le,raw,shape,rfl,rfl⟩ := z_iff.mp ok
  have good := Inspect.emit valid raw
  exact ⟨xs,good,Gzip.decode_iff.mpr ⟨le,good.file⟩,Zlib.decode_iff.mpr ⟨le,zValid shape raw _⟩⟩

theorem converted_g (ok : withGzip supplied refill k bs = some target) :
    ∃ xs, Zlib.decode supplied k bs = some xs ∧ Gzip.decode k target = some xs := by
  obtain ⟨_,xs,_,valid,pre,le,raw,bare,rfl,rfl⟩ := g_iff.mp ok
  exact ⟨xs,Zlib.decode_iff.mpr ⟨le,emitZlib valid pre raw⟩,
    Gzip.decode_iff.mpr ⟨le,(gValid bare).file⟩⟩

end RCompress.Deflate.Repack
