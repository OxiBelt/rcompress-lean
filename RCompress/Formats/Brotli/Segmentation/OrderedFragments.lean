import RCompress.Formats.Brotli.Segmentation.CellPartition

namespace RCompress.Brotli.Segment

namespace Lane

namespace Pieces

theorem occupancy (op : Rewrite) (every first : Bool) (xs : Bytes) :
    (columns op every first xs).map (fun p => !p.isEmpty) = flags op 0 xs := by
  by_cases stop : xs = []
  · subst xs;rfl
  obtain ⟨p,tail,eq,ok,lt⟩ := decompose op stop
  have h : (emit op every first p).isEmpty = false := by
    have := List.length_pos_iff.mpr ok.size.1
    have pos : 0 < (emit op every first p).length := by rw [emitLength];omega
    generalize emit op every first p = v at pos ⊢
    cases v with
    | nil => contradiction
    | cons => rfl
  rw [eq,partition ok,List.map_append,List.map_cons,List.map_replicate,h,
    occupancy op every false tail,framed ok.size ok.final];rfl
termination_by xs.length

theorem ordered (op : Rewrite) (every first : Bool) (xs : Bytes) :
    (columns op every first xs).flatten = walk op every first xs := by
  by_cases stop : xs = []
  · subst xs;simp [columns,stage,walk,applyUnits]
  obtain ⟨p,tail,eq,ok,lt⟩ := decompose op stop
  rw [eq,partition ok,List.flatten_append,List.flatten_cons,List.flatten_replicate_nil,
    List.append_nil,ordered op every false tail,ok.execute]
termination_by xs.length

def packed (op : Rewrite) (every : Bool) (xs : Bytes) : Bytes :=
  (stage op every true xs (prefixFlags op 0 xs)).flatten

theorem packedOk : Correct packed := by
  intro op every xs
  rw [packed,maskEq op xs (widthPos _),← columns,ordered];rfl

theorem width (op : Rewrite) (every first : Bool) (xs : Bytes) :
    (columns op every first xs).length = xs.length := by
  simp [columns,stage]

theorem writes (op : Rewrite) (every first : Bool) (xs : Bytes) :
    ((columns op every first xs).map List.length).sum = xs.length := by
  rw [← List.length_flatten,ordered,walk]
  split
  · exact units_length ..
  · rfl

end Pieces

end Lane

end RCompress.Brotli.Segment
