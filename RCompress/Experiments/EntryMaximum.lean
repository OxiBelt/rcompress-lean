import RCompress.Cost.EntryWidth
import RCompress.Algorithms.ExactPadding

namespace RCompress.Container.Access.Extreme
open Wire ByteGrammar

def hashBytes : Bytes := List.replicate 32 0
def full : Header :=
  ⟨.data .whole ⟨false,some hashBytes⟩,
    .shared (2^62) (⟨true,.hash hashBytes⟩::List.replicate 15 ⟨false,.hash hashBytes⟩)⟩
def tiny : Header := ⟨.metadata,.raw⟩

def entry (width : Nat) (h : Header) : Entry :=
  ⟨5,Pad.field width h.put.length++h.put⟩

def wire (width : Nat) (h : Header) :=
  let e := entry width h
  Pad.field width e.ptr++(Pad.field width e.head.length++e.head)

theorem full_valid : full.Valid := by
  refine ⟨⟨by decide,?_⟩,by decide,by unfold limits;decide,?_⟩
  · intro bs eq
    change some hashBytes = some bs at eq
    cases eq;exact ⟨by unfold Part.hashed;decide,rfl⟩
  · intro r mem
    change r ∈ (⟨true,.hash hashBytes⟩::List.replicate 15 ⟨false,.hash hashBytes⟩) at mem
    rcases List.mem_cons.mp mem with rfl|tail
    · rfl
    · rw [(List.mem_replicate.mp tail).2];rfl

theorem full_len : full.put.length = 590 := by decide +kernel
theorem tiny_len : tiny.put.length = 2 := rfl

theorem accepted {h : Header} (ok : h.Valid) {w : Nat} (low : 1 ≤ w) (high : w ≤ 9)
    (fit : w+h.put.length < 128^w) :
    Entry.parser.accepts (entry w h) (wire w h) ∧
    ∃ r, recover (entry w h) = some r := by
  have one {x : Nat} (lt : x < 128^w) : Varint.field.accepts x (Pad.field w x) :=
    ⟨Pad.spells low lt,by rw [Pad.length];omega⟩
  have address := one (x := 5) (by
    have := Nat.pow_le_pow_right (by decide : 0 < 128) low
    omega)
  have size := one (x := (entry w h).head.length) (by
    rw [entry,List.length_append,Pad.length];exact fit)
  have raw := one (x := h.put.length) (by omega)
  refine ⟨?_,?_⟩
  · exact compose address (bind_pure.mpr ⟨_,blob_iff.mpr ⟨_,size,rfl⟩,rfl⟩)
  · exact ⟨_,recovered (i := 5) (payload := []) raw (Header.written ok)⟩

theorem sharp :
    (∃ e r bs, Entry.parser.accepts e bs ∧ recover e = some r ∧ bs.length = 617) ∧
    (∃ e r bs, Entry.parser.accepts e bs ∧ recover e = some r ∧ bs.length = 5) := by
  obtain ⟨a,ra,b⟩ := accepted full_valid (w := 9) (by decide) (by decide) (by rw [full_len];decide)
  obtain ⟨c,rc,d⟩ := accepted (h := tiny) ⟨trivial,trivial⟩ (w := 1)
    (by decide) (by decide) (by rw [tiny_len];decide)
  exact ⟨⟨_,ra,_,a,b,by simp [wire,entry,Pad.length,full_len]⟩,
    ⟨_,rc,_,c,d,by simp [wire,entry,Pad.length,tiny_len]⟩⟩

end RCompress.Container.Access.Extreme
