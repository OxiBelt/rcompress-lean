import RCompress.Formats.Zstd.TargetMode

namespace RCompress.Zstd.Retarget

/-- Parse exactly one standard frame and return the unmodified tail
    after its header. Keep this byte suffix intact for all alternatives. -/
def separate (xs : Bytes) : Option (Packet × Bytes) := do
  let (h,keep) ← readHeader xs
  let (bs,tail) ← readBlocks h.window (keep.length/3) keep
  let (cs,endBytes) ← readTrailer h.checksum tail
  if endBytes = [] then some (⟨h,bs,cs⟩,keep) else none

variable {z : Packet} {xs keep : Bytes}

theorem separate_iff :
    separate xs = some (z,keep) ↔
      ∃ head body tr, HeaderSpec z.header head ∧
        BlockStream z.header.window z.blocks body ∧ Trailer z.header.checksum z.checksum tr ∧
        xs = head ++ keep ∧ keep = body ++ tr := by
  constructor
  · intro e
    obtain ⟨⟨h,r⟩,hdr,more⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨⟨bs,t⟩,stream,last⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨⟨cs,post⟩,field,done⟩ := Option.bind_eq_some_iff.mp last
    dsimp only at done
    split at done
    next empty =>
      subst post
      cases done
      obtain ⟨head,tag,eq⟩ := header_iff.mp hdr
      obtain ⟨body,shape,parts⟩ := blocks_iff.mp stream
      obtain ⟨tr,ok,tail⟩ := trailer_iff.mp field
      rw [List.append_nil] at tail
      exact ⟨head,body,tr,tag,shape,ok,eq,by rwa [tail] at parts⟩
    next => contradiction
  · rintro ⟨head,body,tr,tag,shape,ok,rfl,rfl⟩
    obtain ⟨h,bs,cs⟩ := z
    have hdr := (header_iff (bs := head ++ (body ++ tr)) (rest := body ++ tr)).mpr
      ⟨head,tag,rfl⟩
    have stream := (blocks_iff (xs := body ++ tr) (tail := tr)).mpr ⟨body,shape,rfl⟩
    have check := (trailer_iff (xs := tr) (rest := [])).mpr ⟨tr,ok,(List.append_nil _).symm⟩
    simp only at hdr stream check
    simp only [separate,hdr,Option.bind_eq_bind,Option.bind_some,stream,check,↓reduceIte]

theorem has_tail : FrameSpec z.frame xs ↔ ∃ keep, separate xs = some (z,keep) := by
  constructor
  · intro h
    cases h with
    | @standard _ _ _ header data tr head bs tail =>
      exact ⟨data ++ tr,separate_iff.mpr ⟨header,data,tr,head,bs,tail,List.append_assoc ..,rfl⟩⟩
  · rintro ⟨keep,e⟩
    obtain ⟨_,_,_,head,blocks,tr,rfl,rfl⟩ := separate_iff.mp e
    rw [← List.append_assoc]
    exact .standard head blocks tr

end RCompress.Zstd.Retarget
