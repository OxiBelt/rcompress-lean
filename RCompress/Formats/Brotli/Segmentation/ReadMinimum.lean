import RCompress.Formats.Brotli.Segmentation.UnitTraffic

namespace RCompress.Brotli.Segment

namespace Lane

namespace Pieces

/-- Logical byte positions fetched by a cell, excluding the start
    mask and instruction metadata. -/
def issued (op : Rewrite) (every first : Bool) (xs : Bytes) (j : Nat) :=
  List.range' j (localCell op every first xs j).length

def trace (op : Rewrite) (every first : Bool) (xs : Bytes) :=
  (List.range xs.length).flatMap (issued op every first xs)

theorem sourceReads (op : Rewrite) (every first : Bool) (xs : Bytes) (j : Nat) :
    issued op every first xs j =
      if (flags op 0 xs)[j]? = some true then
        List.range' j (fragment op xs.toArray j).length else [] := by
  simp only [issued,localCell,cell,List.getElem?_toArray]
  split <;> simp

theorem frontRows {op : Rewrite} {p r : Bytes} (ok : Piece op p r) (every first : Bool) :
    (List.range p.length).flatMap (issued op every first (p++r)) = List.range p.length := by
  have positive := List.length_pos_iff.mpr ok.size.1
  let k := p.length-1
  have e : p.length = k+1 := by unfold k;omega
  have tail : (List.range k).flatMap (fun i => issued op every first (p++r) (i+1)) = [] := by
    rw [List.flatMap_eq_nil_iff]
    intro i h
    rw [issued,nonLeader ok _ _ (by have := List.mem_range.mp h;omega)]
    rfl
  conv => lhs;arg 2;rw [e,List.range_succ_eq_map]
  rw [List.flatMap_cons,List.flatMap_map,tail,List.append_nil,issued,entry ok,emitLength,
    List.range_eq_range']

theorem backRows {op : Rewrite} {p r : Bytes} (ok : Piece op p r) (every first : Bool)
    (j : Nat) :
    issued op every first (p++r) (p.length+j) =
      (issued op every false r j).map (fun i => p.length+i) := by
  rw [issued,issued,later ok,List.map_add_range']

theorem readOnce (op : Rewrite) (every first : Bool) (xs : Bytes) :
    trace op every first xs = List.range xs.length := by
  by_cases h : xs = []
  · subst xs;rfl
  obtain ⟨p,r,eq,ok,short⟩ := decompose op h
  rw [eq,trace,List.length_append,List.range_add,List.flatMap_append,frontRows ok,
    List.flatMap_map]
  have tail := congrArg (List.map (fun i => p.length+i)) (readOnce op every false r)
  rw [trace,List.map_flatMap] at tail
  simp only [backRows ok,tail]
termination_by xs.length

theorem minimum (op : Rewrite) (every first : Bool) (xs : Bytes)
    {candidate : List Nat} (covers : List.range xs.length ⊆ candidate) :
    (trace op every first xs).length ≤ candidate.length := by
  rw [readOnce]
  exact List.nodup_range.length_le_of_subset covers

end Pieces

end Lane

end RCompress.Brotli.Segment
