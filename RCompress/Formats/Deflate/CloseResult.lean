import RCompress.Cost.ClosePrice

namespace RCompress.Deflate.Allocate
open Collect

/-- Projection back to contiguous wires. Keep the range descriptors
    separately so that source changes remain inspectable. -/
structure Result where
  pieces : List Segment
  finalField : Bytes
  bundle : Bundle

def assemble (level cap changes : Nat) (fs : List Entry) : Option Result := do
  let last ← fs.getLast?
  let es ← plan cap changes fs.dropLast
  return ⟨es,last.raw,wrap level fs (transmit es++last.raw)⟩

def convert (level k cap changes : Nat) (bs : Bytes) :=
  (file k bs).bind (assemble level cap changes)

variable {level k cap limit : Nat} {bs x : Bytes} {fs : List Entry} {f : Entry}
    {es : List Segment} {r : Result}

theorem layout :
    assemble level cap limit fs = some r ↔
      ∃ front f es, fs = front++[f] ∧ plan cap limit front = some es ∧
        r = ⟨es,f.raw,wrap level fs (transmit es++f.raw)⟩ := by
  constructor
  · intro hit
    obtain ⟨f,last,more⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨es,parsed,done⟩ := Option.bind_eq_some_iff.mp more
    cases done
    obtain ⟨front,rfl⟩ := List.getLast?_eq_some_iff.mp last
    rw [List.dropLast_concat] at parsed
    exact ⟨front,_,_,rfl,parsed,rfl⟩
  · rintro ⟨front,f,es,rfl,good,rfl⟩
    have last : (front++[f]).getLast? = some f := List.getLast?_eq_some_iff.mpr ⟨_,rfl⟩
    simp only [assemble,last,List.dropLast_concat,good,Option.bind_eq_bind,Option.bind_some,
      Option.pure_def]

theorem accepted (source : file k bs = some (fs++[f])) (hit : plan cap limit fs = some es)
    (level : Nat) :
    ∃ x, Correct k bs (wrap level (fs++[f]) (transmit es++f.raw)) x ∧
      edits es ≤ limit ∧ Efficient cap fs (edits es) (transmit es).length ∧
      ∀ pre n, Open cap fs pre n → n ≤ limit →
        (transmit es++f.raw).length ≤ (pre++f.raw).length := by
  obtain ⟨_,x,ok,max⟩ := file_iff.mp source
  have valid := init ok
  obtain ⟨_,quota,used,cert⟩ := selected valid hit
  have transfer := close cert.valid ok
  refine ⟨x,certified source ok max transfer.encodes level,used,
    efficientResult valid hit,?_⟩
  intro pre n alt cheap
  have := cert.best pre n alt (by omega)
  rw [List.length_append,List.length_append];omega

theorem correct (ok : convert level k cap limit bs = some r) :
    ∃ x fs f, file k bs = some (fs++[f]) ∧ Correct k bs r.bundle x ∧
      r.finalField = f.raw ∧ r.bundle.field = transmit r.pieces++f.raw ∧
      edits r.pieces ≤ limit ∧ Efficient cap fs (edits r.pieces) (transmit r.pieces).length ∧
      ∀ pre n, Open cap fs pre n → n ≤ limit →
        r.bundle.field.length ≤ (pre++f.raw).length := by
  obtain ⟨fs,source,hit⟩ := Option.bind_eq_some_iff.mp ok
  obtain ⟨front,f,es,rfl,plan,rfl⟩ := layout.mp hit
  obtain ⟨x,law⟩ := accepted source plan level
  exact ⟨x,front,f,source,law.1,rfl,rfl,law.2⟩

theorem complete (c : 0 < cap) (level : Nat) :
    (∃ r, convert level k cap limit bs = some r) ↔
      ∃ fs f pre n, file k bs = some (fs++[f]) ∧ Open cap fs pre n ∧ n ≤ limit := by
  constructor
  · rintro ⟨_,hit⟩
    obtain ⟨_,fs,f,source,_,_,_,le,⟨⟨pre,possible,_⟩,_⟩,_⟩ := correct hit
    exact ⟨fs,f,pre,_,source,possible,le⟩
  · rintro ⟨fs,f,pre,n,source,possible,le⟩
    obtain ⟨_,_,valid,_⟩ := file_iff.mp source
    obtain ⟨es,hit⟩ := (admission c (init valid)).mpr ⟨_,_,possible,le⟩
    exact ⟨_,Option.bind_eq_some_iff.mpr ⟨_,source,layout.mpr ⟨_,_,_,rfl,hit,rfl⟩⟩⟩

end RCompress.Deflate.Allocate
