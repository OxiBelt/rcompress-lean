import RCompress.Formats.Zstd.Huffman.Reduction.TailChoice

namespace RCompress.Zstd.Huffman.Reduction
open Wire FSE Alternating

def tails (n : Nat) :=
  ((List.range (min n 10+1)).map (choose n)).filter (fun ps => decide (ps.length ≤ 10))

def atLog (d : Nat) :=
  (values (2^d)).flatMap (fun x =>
    (values (2^d-x.natAbs)).flatMap (fun y =>
      if y = 0 then [] else
        (tails (room (2^d) x y)).map (fun ps => Method.normalized ⟨d,x::y::ps⟩)))

def reduced : List Method := .plain :: (atLog 5 ++ atLog 6)

theorem retain {n : Nat} {ps : Distribution} (ok : Fits n ps) (cap : ps.length ≤ 10) :
    choose n (count ps) ∈ tails n := by
  have floor := unavoidable (putCounts_spec ok)
  have le : count ps < min n 10+1 := by unfold Floor at floor;omega
  exact List.mem_filter.mpr ⟨List.mem_map.mpr ⟨_,List.mem_range.mpr le,rfl⟩,
    decide_eq_true (Nat.le_trans (optimum (putCounts_spec ok)).2.2.1 cap)⟩

theorem member {d : Nat} {x y : Int} {ps : Distribution}
    (v : (Description.mk d (x::y::ps)).Valid 6 12) (live : y ≠ 0) :
    Method.normalized ⟨d,x::y::choose (room (2^d) x y) (count ps)⟩ ∈ reduced := by
  obtain ⟨lo,_,hi,lim,_,fit⟩ := v
  have left := Exchange.residual fit
  rw [Fits,Fits] at fit
  simp only [List.length_cons] at lim
  have hit : Method.normalized ⟨d,x::y::choose (room (2^d) x y) (count ps)⟩ ∈ atLog d := by
    apply List.mem_flatMap.mpr
    refine ⟨x,choices.mpr ⟨fit.1,fit.2.1,fit.2.2.1⟩,?_⟩
    apply List.mem_flatMap.mpr
    refine ⟨y,choices.mpr ⟨fit.2.2.2.1,fit.2.2.2.2.1,fit.2.2.2.2.2.1⟩,?_⟩
    rw [ite_eq_right live]
    exact List.mem_map.mpr ⟨_,retain left (by omega),rfl⟩
  change 5 ≤ d at lo
  change d ≤ 6 at hi
  apply List.mem_cons_of_mem
  apply List.mem_append.mpr
  have : d = 5 ∨ d = 6 := by omega
  rcases this with rfl|rfl
  · exact .inl hit
  · exact .inr hit

end RCompress.Zstd.Huffman.Reduction
