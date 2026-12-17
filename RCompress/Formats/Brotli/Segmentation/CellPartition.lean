import RCompress.Formats.Brotli.Segmentation.RewriteCells

namespace RCompress.Brotli.Segment

namespace Lane

namespace Pieces

def stage (op : Rewrite) (every first : Bool) (xs : Bytes) (marks : List Bool) :=
  let data := xs.toArray
  let bits := marks.toArray
  (List.range xs.length).map (cell op every first data bits)

def columns (op : Rewrite) (every first : Bool) (xs : Bytes) :=
  stage op every first xs (flags op 0 xs)

theorem slot (op : Rewrite) (every first : Bool) (xs : Bytes) (j : Nat) (lo : j < xs.length) :
    (columns op every first xs)[j]? = some (localCell op every first xs j) := by
  simp [columns,stage,localCell,lo]

theorem silent {op : Rewrite} {p rest : Bytes} (ok : Piece op p rest)
    (every first : Bool) :
    (List.range p.length).map (localCell op every first (p++rest)) =
      emit op every first p :: List.replicate (p.length-1) [] := by
  obtain ⟨k,len⟩ := Nat.exists_eq_succ_of_ne_zero
    (Nat.ne_of_gt (List.length_pos_iff.mpr ok.size.1))
  rw [len,List.range_succ_eq_map,List.map_cons,entry ok,List.map_map,Nat.succ_sub_one]
  have e : (List.range k).map (localCell op every first (p++rest) ∘ Nat.succ) =
      (List.range k).map (fun _ => []) := by
    apply List.map_congr_left
    intro i h
    exact nonLeader ok _ _ (by have := List.mem_range.mp h;omega)
  rw [e,List.map_const',List.length_range]

theorem partition {op : Rewrite} {p rest : Bytes} (ok : Piece op p rest)
    (every first : Bool) :
    columns op every first (p++rest) =
      (emit op every first p :: List.replicate (p.length-1) []) ++
        columns op every false rest := by
  change (List.range (p++rest).length).map (localCell op every first (p++rest)) = _
  rw [List.length_append,List.range_add,List.map_append,silent ok,List.map_map]
  congr 1
  change _ = (List.range rest.length).map (localCell op every false rest)
  apply List.map_congr_left
  intro i _
  exact later ok _ _ i

end Pieces

end Lane

end RCompress.Brotli.Segment
