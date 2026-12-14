import RCompress.Formats.Zstd.ProjectionMeaning
import RCompress.Formats.Zstd.FrameFuel

namespace RCompress.Zstd.Compact
open Seq.Count Wire

def body (bs : List Block) := bs.flatMap Block.bytes

variable {bs : List Block} {w : Nat} {data tr : Bytes} {sum : Option Nat} {flag : Bool}

theorem stream_shape (ok : BlockStream w bs data) : data = body bs := by
  induction ok with
  | last head _ =>
    obtain ⟨_,rfl⟩ := Block.shape_iff.mp head
    simp [body]
  | more head _ _ ih =>
    obtain ⟨_,rfl⟩ := Block.shape_iff.mp head
    rw [ih];rfl

theorem carry (p : Rule) (ok : BlockStream w bs data) :
    BlockStream w (bs.map (patch p)) (body (bs.map (patch p))) := by
  induction ok with
  | @last b bits head done =>
    have valid := shape p (Block.shape_iff.mp head).1
    simp only [List.map_cons,List.map_nil,body,List.flatMap_cons,List.flatMap_nil,List.append_nil]
    exact .last (Block.shape_iff.mpr ⟨valid,rfl⟩) ((layout p b).1.trans done)
  | @more b bits bs rest head notLast _ ih =>
    exact .more (Block.shape_iff.mpr ⟨shape p (Block.shape_iff.mp head).1,rfl⟩)
      ((layout p b).1.trans notLast) ih

def original (xs : Bytes) : Bytes :=
  let pre := xs.take 18
  match readHeader pre with
  | none => []
  | some (_,tail) => pre.take (pre.length-tail.length)

theorem original_eq {h : Header} {head : Bytes} (ok : HeaderSpec h head) (tail : Bytes) :
    original (head++tail) = head := by
  have bound : head.length ≤ 18 := by
    obtain ⟨r,_,_,rfl⟩ := header_shape.mp ok
    exact r.size_range.2
  have first := (header_iff (bs := head++tail.take (18-head.length))).mpr ⟨_,ok,rfl⟩
  simp only [original,List.take_append,List.take_of_length_le bound,first,List.length_append,
    Nat.add_sub_cancel]
  simp

def trailer (cs : Option Nat) := (cs.map (little 4)).getD []

theorem end_field (ok : Trailer flag sum tr) : trailer sum = tr := by
  cases flag <;> cases sum <;> simp only [Trailer] at ok
  all_goals first | contradiction | (subst tr;rfl) | exact (leField_iff.mp ok).2.symm

end RCompress.Zstd.Compact
