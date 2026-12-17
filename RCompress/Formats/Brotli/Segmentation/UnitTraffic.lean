import RCompress.Formats.Brotli.Segmentation.UniqueReadback

namespace RCompress.Brotli.Segment

namespace Lane

namespace Pieces

def volume (op : Rewrite) (xs : Bytes) :=
  gatherSize op xs.toArray (flags op 0 xs).toArray

theorem atHead {op : Rewrite} {p r : Bytes} (ok : Piece op p r)
    {i : Nat} (live : i < p.length) : volume op (p++r) i = p.length := by
  have own := atStart ok.size live (flags op 0 r)
  rw [volume,gatherSize,anchor_eq,framed ok.size ok.final,nearest own,source,
    List.drop_zero,ok.slice.1]

theorem atTail {op : Rewrite} {p r : Bytes} (ok : Piece op p r)
    {i : Nat} (live : i < r.length) :
    volume op (p++r) (p.length+i) = volume op r i := by
  obtain ⟨a,_,_,_,_,own,_,_⟩ := describes op true true r i live
  have shiftedOwner := own.shift (markers p)
  rw [markerSize ok.size.1] at shiftedOwner
  simp only [volume,gatherSize,anchor_eq,framed ok.size ok.final,nearest shiftedOwner,
    nearest own,source]
  rw [← List.drop_drop,List.drop_left]

theorem split {op : Rewrite} {p r : Bytes} (ok : Piece op p r) :
    reads op (p++r) = p.length*p.length + reads op r := by
  change ((List.range (p++r).length).map (volume op (p++r))).sum = _
  have head : (List.range p.length).map (volume op (p++r)) =
      (List.range p.length).map (fun _ => p.length) :=
    List.map_congr_left (fun _ live => atHead ok (List.mem_range.mp live))
  have tail : (List.range r.length).map (volume op (p++r) ∘ (p.length+·)) =
      (List.range r.length).map (volume op r) :=
    List.map_congr_left (fun _ live => atTail ok (List.mem_range.mp live))
  rw [List.length_append,List.range_add,List.map_append,head,List.map_map,tail,List.sum_append,
    List.map_const',List.length_range,List.sum_replicate_nat]
  rfl

theorem squares (op : Rewrite) (every first : Bool) (xs : Bytes) :
    reads op xs = ((columns op every first xs).map (fun p => p.length*p.length)).sum := by
  by_cases h : xs = []
  · subst xs;rfl
  obtain ⟨p,r,eq,ok,short⟩ := decompose op h
  rw [eq,split ok,partition ok,List.map_append,List.sum_append,List.map_cons,List.sum_cons,
    emitLength,List.map_replicate,List.sum_replicate_nat,squares op every false r]
  simp
termination_by xs.length

end Pieces

end Lane

end RCompress.Brotli.Segment
