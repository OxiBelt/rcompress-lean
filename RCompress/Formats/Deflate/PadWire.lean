import RCompress.Cost.PadSeam

namespace RCompress.Deflate.Splice.Pad
open Wire Align LZ

def trailing (left : Bytes) (xs : List Piece) := (unpack left).drop (position xs)

def attach (left : Bytes) (xs : List Piece) (cap : Nat) : Option Bytes := do
  let p := position xs
  let h := trailing left xs
  let m ← pick p cap h
  return commit (xs++code p h m)

def link (w base k cap : Nat) (left right : Bytes) := do
  let (xs,s) ← rawRead .complete w base k left
  let _ ← rawRead .complete w 0 (k-s.size) right
  let pre ← attach left xs cap
  return pre++right

variable {w k cap : Nat} {h x y left right pre out : Bytes} {xs ys : List Piece}
    {s t : Credit.Span}

theorem locate (ok : Accept .complete w h left xs s x) :
    (trailing left xs).length = padding (endAt 0 xs) ∧
    unpack left = encode 0 xs ++ trailing left xs := by
  obtain ⟨⟨tail,ts,valid,small,_⟩⟩ := ok
  have h := congrArg List.length valid.consumed
  rw [unpack_length,List.length_append] at h
  rw [trailing,position,end_eq,endAt,Nat.zero_add,valid.consumed,List.drop_left]
  exact ⟨by unfold padding;omega,rfl⟩

theorem available (ok : Accept .complete w h left xs s x) :
    (∃ pre, attach left xs cap = some pre) ↔
      ∃ ps, Fits (endAt 0 xs) cap (trailing left xs) ps := by
  rw [← possible (locate ok).1]
  have eq : position xs = endAt 0 xs := end_eq 0 xs
  simp only [attach,eq,Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def,
    Option.some.injEq];grind

theorem written (u : Accept .complete w h left xs s x)
    (v : Accept .complete w [] right ys t y)
    (reply : attach left xs cap = some pre) :
    Stream .complete w h (x++y) (pre++right) ∧
    left.length ≤ pre.length ∧ pre.length ≤ left.length+11 ∧
    ∃ rest, unpack pre = Align.before 0 xs ++ trailing left xs ++ rest := by
  obtain ⟨m,hit,done⟩ := Option.bind_eq_some_iff.mp reply
  have p : position xs = endAt 0 xs := end_eq 0 xs
  rw [p] at hit done
  cases done
  have fits := valid (locate u).1 hit
  have le := bounded (locate u).1 hit
  rw [← u.length] at le
  refine ⟨?_,le.1,le.2,kept fits⟩
  obtain ⟨_,_,shape,short,_⟩ := v.source
  have before := u.actual.2.1.combine (Align.filler fits.valid w)
  rw [List.append_nil] at before
  obtain ⟨_,path,valid⟩ := before.combine v.actual.2.1
  exact ⟨_,_,Live.path_stream _ _ _ _ _ (path.valid (by simp [shape.nonempty]) _)
    valid,short,Align.graft (aligned fits) shape.nonempty shape.consumed⟩

theorem admission :
    link w h.length k cap left right = some out ↔
    ∃ x y xs ys s t pre, Accept .complete w h left xs s x ∧
      Accept .complete w [] right ys t y ∧ (x++y).length ≤ k ∧
      attach left xs cap = some pre ∧ out = pre++right := by
  constructor
  · intro hit
    obtain ⟨⟨_,_⟩,first,next⟩ := Option.bind_eq_some_iff.mp hit
    obtain ⟨⟨_,_⟩,second,more⟩ := Option.bind_eq_some_iff.mp next
    obtain ⟨_,reply,done⟩ := Option.bind_eq_some_iff.mp more
    cases done
    obtain ⟨_,u,a⟩ := recognized.mp first
    obtain ⟨_,v,b⟩ := (recognized (h := [])).mp second
    have := u.actual.2.2.2
    exact ⟨_,_,_,_,_,_,_,u,v,by rw [List.length_append];omega,reply,rfl⟩
  · rintro ⟨x,y,xs,ys,s,t,pre,u,v,le,hit,rfl⟩
    rw [List.length_append] at le
    have size := u.actual.2.2.2
    have l := (recognized (k := k)).mpr ⟨_,u,by omega⟩
    have r := (recognized (k := k-s.size)).mpr ⟨_,v,by omega⟩
    rw [List.length_nil] at r
    simp only [link,l,Option.bind_eq_bind,Option.bind_some,r,hit,Option.pure_def]

end RCompress.Deflate.Splice.Pad
