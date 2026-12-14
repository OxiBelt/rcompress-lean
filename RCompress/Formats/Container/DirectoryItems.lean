import RCompress.Cost.EntryPeeks
import RCompress.Cost.DirectoryVolume

namespace RCompress.Container.Access
open Wire

inductive Items : List Row → Bytes → Prop where
  | nil : Items [] []
  | cons {r rs bs tail} : Item r bs → Items rs tail → Items (r::rs) (bs++tail)

variable {rs : List Row} {es : List Entry} {bs : Bytes}

theorem Items.valid (ok : Items rs bs) (rev : List Row) :
    ∃ es, ByteGrammar.Sequence Entry.parser es bs ∧ loop rev es = some (rev.reverse++rs) := by
  induction ok generalizing rev with
  | nil => exact ⟨[],.nil,by simp [loop]⟩
  | @cons r rs head tail hit _ ih =>
    obtain ⟨e,word,seen⟩ := hit
    obtain ⟨xs,seq,run⟩ := ih (r::rev)
    exact ⟨_,.cons word seq,by simp [loop,seen,run]⟩

theorem listed_items (word : ByteGrammar.Sequence Entry.parser es bs)
    {rev out : List Row} (run : loop rev es = some out) :
    ∃ rows, Items rows bs ∧ out = rev.reverse++rows := by
  induction word generalizing rev with
  | nil => cases run;exact ⟨[],.nil,by simp⟩
  | @cons x a xs b valid _ ih =>
    obtain ⟨r,got,more⟩ := Option.bind_eq_some_iff.mp run
    obtain ⟨rows,ok,rfl⟩ := ih more
    exact ⟨_,.cons ⟨_,valid,got⟩ ok,by simp⟩

theorem items_iff : Items rs bs ↔
    ∃ es, ByteGrammar.Sequence Entry.parser es bs ∧ loop [] es = some rs := by
  constructor
  · intro ok;exact ok.valid []
  · rintro ⟨_,ok,run⟩
    obtain ⟨rows,valid,rfl⟩ := listed_items ok run
    exact valid

theorem volume_cons (r : Row) (rs : List Row) :
    volume (r::rs) = r.charge+volume rs := by simp [volume]

end RCompress.Container.Access
