import RCompress.Formats.Brotli.ModeRow

namespace RCompress.Brotli.Bridge
open Wire Resize

def render (b : Bool) (pos : Nat) : List Row → Bits
  | [] => []
  | r::rs =>
    let a := r.bits b pos
    a ++ render b (pos+a.length) rs

/-- Phase-independent derivation. -/
inductive Program (e : Environment) :
    History → History → List Row → List Site → Prop where
  | last {h out row ss} : Block e h true out row ss → Program e h out [row] ss
  | more {h mid out row rs xs ys} :
      Block e h false mid row xs → Program e mid out rs ys → Program e h out (row::rs) (xs++ys)

/-- Independently constrain the decoder derivation to ordinary support. -/
inductive Segment (e : Environment) (pos : Nat) (h : History) :
    Bool → History → Bits → Prop where
  | block {head a next b} : header.accepts head a →
    Compatible e (pos+a.length) h head.kind next b →
    Segment e pos h head.last next (a++b)

inductive Portable (e : Environment) : Nat → History → History → Bits → Prop where
  | last {pos h out bs} : Segment e pos h true out bs → Portable e pos h out bs
  | more {pos h mid out a b} : Segment e pos h false mid a →
    Portable e (pos+a.length) mid out b → Portable e pos h out (a++b)

variable {e : Environment} {pos w : Nat} {h out : History} {last : Bool}
  {row : Row} {rs : List Row} {ss : List Site} {bs : Bits}

theorem Segment.normal (source : MetaBlock e pos h last out bs) (mode : e.large = false) :
    Segment e pos h last out bs := by
  cases source with | block tag data => exact .block tag (ordinary data mode)

theorem Portable.normal (source : Sequence e pos h out bs) (mode : e.large = false) :
    Portable e pos h out bs := by
  induction source with
  | last head => exact .last (Segment.normal head mode)
  | more head _ ih => exact .more (Segment.normal head mode) ih

theorem segment_iff :
    Segment e pos h last out bs ↔
      ∃ row ss, Block e h last out row ss ∧ bs = row.bits e.large pos := by
  constructor
  · intro spec
    cases spec with
    | block tag data =>
      obtain ⟨_,_,ok,rfl⟩ := compatible_iff.mp data
      exact ⟨_,_,.part tag ok,rfl⟩
  · rintro ⟨_,_,yes,rfl⟩
    cases yes with
    | part tag data => exact .block tag (compatible_iff.mpr ⟨_,_,data,rfl⟩)

theorem Program.erase (ok : Program e h out rs ss) (pos : Nat) :
    Sequence e pos h out (render e.large pos rs) := by
  induction ok generalizing pos with
  | last head => rw [render,render,List.append_nil]; exact .last (head.erase _)
  | more head _ ih => exact .more (head.erase _) (ih _)

theorem portable_iff : Portable e pos h out bs ↔
    ∃ rs ss, Program e h out rs ss ∧ bs = render e.large pos rs := by
  constructor
  · intro valid
    induction valid with
    | last part =>
      obtain ⟨_,_,head,rfl⟩ := segment_iff.mp part
      exact ⟨_,_,.last head,by rw [render,render,List.append_nil]⟩
    | more part _ ih =>
      obtain ⟨_,_,head,rfl⟩ := segment_iff.mp part
      obtain ⟨_,_,later,rfl⟩ := ih
      exact ⟨_,_,.more head later,rfl⟩
  · rintro ⟨_,_,ok,rfl⟩
    induction ok generalizing pos with
    | last head =>
      rw [render,render,List.append_nil]
      exact .last (segment_iff.mpr ⟨_,_,head,rfl⟩)
    | more head _ ih => exact .more (segment_iff.mpr ⟨_,_,head,rfl⟩) ih

theorem Program.move (ok : Program e h out rs ss)
    (same : Stable e.sources.lz.size e.window w ss) (b : Bool) :
    Program (reframe e w b) h out rs ss := by
  induction ok with
  | last head => exact .last (head.move same b)
  | more head _ ih =>
    rw [Stable,List.forall_mem_append] at same
    exact .more (head.move same.1 b) (ih same.2)

theorem Program.bounded (ok : Program e h out rs ss) :
    bound ss ≤ out.bytes.size ∧ 1 ≤ rs.length ∧ ∀ pos, rs.length ≤ (render e.large pos rs).length := by
  induction ok with
  | last head =>
    refine ⟨head.bounded,by simp,fun pos => ?_⟩
    rw [render,render,List.append_nil]
    exact (head.erase pos).progress
  | more head later ih =>
    rw [append]
    refine ⟨Nat.max_le.mpr ⟨Nat.le_trans head.bounded (later.erase 0).grows,ih.1⟩,
      by simp,fun pos => ?_⟩
    have len := (head.erase pos).progress
    rw [render,List.length_cons,List.length_append]
    exact Nat.le_trans (Nat.add_le_add (ih.2.2 _) len) (Nat.le_of_eq (Nat.add_comm ..))

end RCompress.Brotli.Bridge
