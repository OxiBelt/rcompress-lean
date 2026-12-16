import RCompress.Formats.Zstd.Huffman.Reduction.PrefixCost

namespace RCompress.Zstd.Huffman.Reduction
open Wire FSE Alternating

def visible (i : Nat) := min i 2

variable {m : Nat} {ps qs : Distribution}

theorem hidden (h : Fits m ps) :
    (tickets ps 2).map visible = List.replicate (m-count ps) 2 ∧
    (reserves ps 2).map visible = List.replicate (count ps) 2 := by
  have eq := allocated h 2
  have high (i : Nat) (hit : i ∈ tickets ps 2 ∨ i ∈ reserves ps 2) : visible i = 2 := by
    have bill := symbol_count h 2 i
    apply Nat.min_eq_right
    rcases hit with x|x
    · have := List.count_pos_iff.mpr x;split at bill <;> omega
    · have := List.count_pos_iff.mpr x;split at bill <;> omega
  rw [← reserved ps 2,show m-(reserves ps 2).length = (tickets ps 2).length by omega]
  exact ⟨List.map_eq_replicate_iff.mpr (fun i x => high i (.inl x)),
    List.map_eq_replicate_iff.mpr (fun i x => high i (.inr x))⟩

theorem projected (x y : Int) (p : Fits m ps) (q : Fits m qs) (same : count ps = count qs) :
    (regular (x::y::ps)).map visible = (regular (x::y::qs)).map visible ∧
    (rare (x::y::ps)).map visible = (rare (x::y::qs)).map visible := by
  change (tickets (x::y::ps) 0).map visible = (tickets (x::y::qs) 0).map visible ∧
    (reserves (x::y::ps) 0).map visible = (reserves (x::y::qs) 0).map visible
  simp only [tickets_cons,reserves_cons,List.map_append,(hidden p).1,(hidden q).1,
    (hidden p).2,(hidden q).2,same]
  trivial

theorem positions_eq (log : Nat) (x y : Int) (p : Fits m ps) (q : Fits m qs)
    (same : count ps = count qs) :
    (placements log (x::y::ps)).map (Prod.map id visible) =
    (placements log (x::y::qs)).map (Prod.map id visible) := by
  obtain ⟨freq,rareEq⟩ := projected x y p q same
  have len := congrArg List.length rareEq
  simp only [List.length_map] at len
  simp only [placements,List.map_append,← List.zip_map_right,freq,rareEq,len]

end RCompress.Zstd.Huffman.Reduction
