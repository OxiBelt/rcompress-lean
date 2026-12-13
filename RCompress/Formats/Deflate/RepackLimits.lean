import RCompress.Formats.Deflate.RepackFuse

namespace RCompress.Deflate.Repack
open LZ Context Inspect

variable {bs body xs : Bytes} {h : Zlib.Header} {v : Data} {ts : List Token}
    {k refill level : Nat} {supplied : Option Bytes}

theorem acceptsZ :
    (∃ out, toZlib refill k level bs = some out) ↔
      ∃ xs, Gzip.Member xs bs ∧ xs.length ≤ k := by
  rw [reuseZ]
  constructor
  · rintro ⟨_,ok⟩
    obtain ⟨_,_,_,_,valid,le,raw,_,rfl,rfl⟩ := z_iff.mp ok
    exact ⟨_,Inspect.emit valid raw,le⟩
  · rintro ⟨xs,member,le⟩
    obtain ⟨_,_,read⟩ := fromMember member le refill []
    rw [List.append_nil] at read
    obtain ⟨valid,eq,y,stream,limit,same⟩ := member_iff.mp read
    obtain ⟨_,code,_⟩ := Context.split.mp stream
    rw [List.append_nil,← same] at eq
    exact ⟨_,z_iff.mpr ⟨_,_,_,_,valid,limit,stream,code,eq,rfl⟩⟩

theorem requires (form : Spells .complete body ts) (uses : 0 < (Credit.bill ts).seed) :
    ¬∃ y, Stream .complete 32768 [] y body := by
  rintro ⟨_,code⟩
  have room := (Credit.possible.mp ⟨_,form.output.mp code⟩).2.1
  exact Nat.not_le_of_gt uses room

theorem acceptsG (read : zlib supplied refill k bs = some (⟨h,v,body⟩,[]))
    (form : Spells .complete body ts) :
    toGzip supplied refill k bs =
      if (Credit.bill ts).seed = 0 then some (gFrame v body) else none := by
  rw [reuseG,withGzip,read]
  simp [(tokens_iff (refill := refill)).mpr form]

theorem excluded (read : zlib supplied refill k bs = some (⟨h,v,body⟩,[])) :
    toGzip supplied refill k bs = none ↔ ¬∃ y, Stream .complete 32768 [] y body := by
  obtain ⟨_,_,_,x,raw,_,_⟩ := zlib_iff.mp read
  obtain ⟨_,form,_⟩ := Context.split.mp raw
  rw [acceptsG read form]
  split
  next free =>
    have e := (detach form raw).mpr free
    simp [show ∃ y, Stream .complete 32768 [] y body from ⟨_,e⟩]
  next needs => exact iff_of_true rfl (requires form (Nat.pos_of_ne_zero needs))

end RCompress.Deflate.Repack
