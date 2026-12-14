import RCompress.Formats.Deflate.AliasStream

namespace RCompress.Deflate.Variant
open Wire LZ

variable {rule : Dynamic.Rule} {pos w k : Nat} {h out xs suffix : Bytes}
  {bs : Bits} {last : Bool}

theorem from_block (valid : Block rule w pos h last out bs) :
    ∃ r, Section rule pos last r bs ∧ Expands (Fused.policy w) h r.atoms out := by
  cases valid with
  | stored raw => exact ⟨_,.stored raw,literals ..⟩
  | fixed spec =>
    obtain ⟨ts,events,expanded⟩ := spec
    exact ⟨_,.fixed (Events.strict events),expanded⟩
  | dynamic header spec =>
    obtain ⟨ts,events,expanded⟩ := spec
    exact ⟨_,.coded header (Events.strict events),expanded⟩

theorem from_script (valid : StreamBits rule w pos h out bs) :
    ∃ rs, Script rule pos rs bs ∧ Expands (Fused.policy w) h (atoms rs) out := by
  induction valid with
  | last endMark =>
    obtain ⟨r,word,step⟩ := from_block endMark
    exact ⟨_,.last word,by rwa [one]⟩
  | cons start _ ih =>
    obtain ⟨r,head,step⟩ := from_block start
    obtain ⟨rs,body,more⟩ := ih
    exact ⟨_,.more head body,expands_append.mpr ⟨_,_,step,more,rfl⟩⟩

theorem accepts (ok : Stream rule w h out xs) : File rule w h out xs := by
  obtain ⟨data,pad,spec,short,eq⟩ := ok
  obtain ⟨rs,body,run⟩ := from_script spec
  exact ⟨rs,⟨_,_,body,short,eq⟩,run⟩

theorem preserves (ok : readStream rule w h k xs = some (out,suffix)) :
    receive rule w h k xs = some (out,suffix) := by
  obtain ⟨bound,_,valid,rfl⟩ := stream_iff.mp ok
  exact file_iff.mpr ⟨bound,_,accepts valid,rfl⟩

theorem Script.pack {rs : List Record} (ok : Script rule 0 rs bs) :
    Program rule rs (Wire.pack bs) :=
  ⟨bs,List.replicate (padding bs.length) false,ok,
    by rw [List.length_replicate];exact Nat.mod_lt _ (by decide),unpack_pack _⟩

end RCompress.Deflate.Variant
