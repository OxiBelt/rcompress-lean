import RCompress.Formats.Zstd.FrameCut
import RCompress.Formats.Zstd.FramePareto
import RCompress.Formats.Zstd.RingDecode

namespace RCompress.Zstd.Retarget

structure Plan where
  original : Header
  request : Request
  keep : Bytes

def Plan.headers (a : Plan) (allow : Forms) := frontier a.request allow

def Plan.emit (a : Plan) (r : RawHeader) := r.bytes ++ a.keep

/-- For externally validated frames only. The projection skips the
    entropy-coded literal data and does no checksum verification. -/
def trusted (p : Policy) (g : Goal) (xs : Bytes) : Option Plan := do
  let (z,keep) ← separate xs
  let q ← inspect p g z
  return ⟨z.header,q,keep⟩

/-- Validate the entire source before using its geometry. A successful
    plan may still have no admissible output under a requested policy. -/
def checked (p : Policy) (g : Goal) (k : Nat) (xs : Bytes) : Option Plan := do
  let (z,keep) ← separate xs
  let _ ← SplitReplay.single p k z.frame
  let q ← inspect p g z
  return ⟨z.header,q,keep⟩

def Records (p : Policy) (g : Goal) (xs out : Bytes) (a : Plan) :=
  ∃ z : Packet, ∃ body tr head, HeaderSpec z.header head ∧ xs = head ++ a.keep ∧
    a.keep = body ++ tr ∧ z.header = a.original ∧ source p z body tr out ∧
    inspect p g z = some a.request

variable {p : Policy} {g : Goal} {k : Nat} {xs out : Bytes} {a : Plan} {z : Packet}

theorem ready (tag : FrameSpec z.frame xs) (run : FrameOutput p z.frame out) (g : Goal) :
    ∃ a, trusted p g xs = some a ∧ Records p g xs out a := by
  obtain ⟨keep,part⟩ := has_tail.mp tag
  obtain ⟨head,body,tr,header,blocks,cs,eq,suffixEq⟩ := separate_iff.mp part
  have ok : source p z body tr out := ⟨blocks,cs,run⟩
  obtain ⟨q,got,_⟩ := complete ok g
  exact ⟨⟨z.header,q,keep⟩,by simp [trusted,part,got],z,body,tr,head,header,eq,suffixEq,
    rfl,ok,got⟩

theorem checked_iff :
    checked p g k xs = some a ↔ ∃ out, Records p g xs out a ∧ out.length ≤ k := by
  rw [checked]
  simp only [SplitReplay.single_eq]
  constructor
  · intro e
    obtain ⟨⟨z,keep⟩,separateEq,more⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨result,bodyEq,tail⟩ := Option.bind_eq_some_iff.mp more
    obtain ⟨q,price,done⟩ := Option.bind_eq_some_iff.mp tail
    cases done
    obtain ⟨h,b,t,tag,blocks,cs,eq,keepEq⟩ := separate_iff.mp separateEq
    obtain ⟨sem,le⟩ := (frame_exact p ..).mp bodyEq
    exact ⟨result,⟨z,b,t,h,tag,eq,keepEq,rfl,⟨blocks,cs,sem⟩,price⟩,le⟩
  · rintro ⟨out,⟨z,b,t,h,tag,eq,suffixEq,header,⟨blocks,cs,sem⟩,price⟩,le⟩
    have part := (separate_iff (z := z) (keep := a.keep)).mpr
      ⟨h,b,t,tag,blocks,cs,eq,suffixEq⟩
    have accepted := (frame_exact p ..).mpr ⟨sem,le⟩
    simp only [part,Option.bind_eq_bind,Option.bind_some,accepted,price,Option.pure_def,header]

theorem verified : (checked p g k xs).isSome = true ↔
    ∃ z : Packet, ∃ out, FrameSpec z.frame xs ∧ FrameOutput p z.frame out ∧ out.length ≤ k := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨a,e⟩
    obtain ⟨ys,⟨z,b,t,head,tag,eq,suffixEq,_,⟨blocks,cs,sem⟩,_⟩,le⟩ := checked_iff.mp e
    exact ⟨z,ys,has_tail.mpr ⟨a.keep,separate_iff.mpr
      ⟨head,b,t,tag,blocks,cs,eq,suffixEq⟩⟩,sem,le⟩
  · rintro ⟨z,ys,tag,run,le⟩
    obtain ⟨a,_,record⟩ := ready tag run g
    exact ⟨a,checked_iff.mpr ⟨ys,record,le⟩⟩

theorem Records.output (valid : Records p g xs out a) {r : RawHeader} {allow : Forms}
    (chosen : r ∈ a.headers allow) {rule : WindowRule} (request : g.requires rule) :
    Stream (g.apply p rule) (a.emit r) out ∧
    (a.emit r).length = r.bytes.length + a.keep.length ∧ r.desc.unused = false := by
  obtain ⟨z,b,t,head,_,_,keep,_,ok,price⟩ := valid
  have good := delivered ok price (List.mem_filter.mp chosen).1
  exact ⟨by rw [Plan.emit,keep]; exact good.stream request,List.length_append,good.1⟩

end RCompress.Zstd.Retarget
