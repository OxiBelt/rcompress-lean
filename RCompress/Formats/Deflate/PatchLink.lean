import RCompress.Cost.PatchPrice

namespace RCompress.Deflate.Splice.Patch
open Wire Align LZ

/-- Both operands must be independently valid and in budget.
    The edit references the unmodified left bytes, followed
    by the entire right operand. -/
def request (w base k cap edits : Nat) (a b : Bytes) := do
  let (ps,s) ← rawRead .complete w base k a
  let _ ← rawRead .complete w 0 (k-s.size) b
  issue a.toArray (scan 0 ps) cap edits

def join (w base k cap edits : Nat) (a b : Bytes) :=
  (request w base k cap edits a b).map fun e => e.apply a ++ b

variable {w k cap edits : Nat} {h a b x y : Bytes} {ps qs pad : List Piece}
    {s t : Credit.Span} {e : Edit}

theorem wire (u : Accept .complete w h a ps s x) (v : Accept .complete w [] b qs t y)
    (allowed : Permitted a ps cap edits pad) :
    Stream .complete w h (x++y) (commit (ps++pad)++b) := by
  obtain ⟨_,_,shape,short,_⟩ := v.source
  have before := u.actual.2.1.combine (Align.filler allowed.blocks w)
  rw [List.append_nil] at before
  obtain ⟨_,path,valid⟩ := before.combine v.actual.2.1
  exact ⟨_,_,Live.path_stream _ _ _ _ _ (path.valid (by simp [shape.nonempty]) _)
    valid,short,Align.graft allowed.boundary shape.nonempty shape.consumed⟩

def Agrees (e : Edit) (a : Bytes) (ps : List Piece) (cap edits : Nat) :=
  Good a.length e ∧
  e.tail.length ≤ (if edits = 1 then 11 else 6) ∧
  (changed a (e.apply a)).length = e.touched a.length ∧ e.touched a.length ≤ edits ∧
  (∃ pad, Permitted a ps cap edits pad ∧ e.apply a = commit (ps++pad)) ∧
  ∀ pad, Permitted a ps cap edits pad → (e.apply a).length ≤ (commit (ps++pad)).length

theorem script (ok : Accept .complete w h a ps s x)
    (hit : issue a.toArray (scan 0 ps) cap edits = some e) : Agrees e a ps cap edits := by
  have loc := located ok
  have least (pad) := shortest (ps := pad) loc hit
  rw [issues loc] at hit
  obtain ⟨pad,accept,rfl⟩ := Option.map_eq_some_iff.mp hit
  have valid := safe loc accept
  have same := Patch.edits loc valid.boundary
  rw [Agrees,rewrite loc]
  exact ⟨good loc,limit loc accept,same.symm,Nat.le_trans (Nat.le_of_eq same) valid.changes,
    ⟨_,valid,rfl⟩,by simpa only [rewrite loc] using least⟩

theorem success (hit : request w h.length k cap edits a b = some e) :
    ∃ x y ps qs s t, Accept .complete w h a ps s x ∧ Accept .complete w [] b qs t y ∧
      (x++y).length ≤ k ∧ Agrees e a ps cap edits ∧
      Stream .complete w h (x++y) (e.apply a++b) := by
  obtain ⟨⟨_,_⟩,first,next⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨⟨_,_⟩,second,reply⟩ := Option.bind_eq_some_iff.mp next
  obtain ⟨_,u,le⟩ := recognized.mp first
  obtain ⟨_,v,room⟩ := (recognized (h := [])).mp second
  have ok := script u reply
  obtain ⟨pad,legal,same⟩ := ok.2.2.2.2.1
  have len := u.actual.2.2.2
  exact ⟨_,_,_,_,_,_,u,v,by rw [List.length_append];omega,ok,by rw [same];exact wire u v legal⟩

theorem available :
    (∃ e, request w h.length k cap edits a b = some e) ↔
    ∃ x y ps qs s t pad, Accept .complete w h a ps s x ∧ Accept .complete w [] b qs t y ∧
      (x++y).length ≤ k ∧ Permitted a ps cap edits pad := by
  constructor
  · rintro ⟨e,hit⟩
    obtain ⟨_,_,_,_,_,_,u,v,le,agree,_⟩ := success hit
    obtain ⟨_,perm,_⟩ := agree.2.2.2.2.1
    exact ⟨_,_,_,_,_,_,_,u,v,le,perm⟩
  · rintro ⟨x,y,ps,qs,s,t,pad,u,v,le,perm⟩
    rw [List.length_append] at le
    have size := u.actual.2.2.2
    have first := (recognized (k := k)).mpr ⟨_,u,by omega⟩
    have second := (recognized (k := k-s.size)).mpr ⟨_,v,by omega⟩
    rw [List.length_nil] at second
    simp only [request,first,Option.bind_eq_bind,Option.bind_some,second]
    exact (exact (located u)).mpr ⟨_,perm⟩

end RCompress.Deflate.Splice.Patch
