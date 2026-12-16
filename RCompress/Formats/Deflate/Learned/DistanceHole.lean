import RCompress.Formats.Deflate.Learned.DistanceCapacity

namespace RCompress.Deflate.Learned
open PrefixCode.Dual RCompress.Deflate.Dynamic

def Has (b : Books) (n : Nat) := ∃ i, Active b i ∧ charge b i = n

def rates (b : Books) :=
  ((List.range 30).filter (fun i => decide (0 < width b i))).map (charge b)

theorem occurs {b : Books} {n : Nat} : n ∈ rates b ↔ Has b n := by
  simp only [rates,List.mem_map,List.mem_filter,List.mem_range,decide_eq_true_eq]
  exact Iff.rfl

theorem incompatible (b : Books) (h1 : Has b 1) (h2 : Has b 2)
    (h3 : Has b 3) (h4 : Has b 4) (h5 : Has b 5) (h6 : Has b 6) : False := by
  obtain ⟨i,hi,ei⟩ := h1
  obtain ⟨j,hj,ej⟩ := h2
  obtain ⟨k,hk,ek⟩ := h3
  obtain ⟨l,hl,el⟩ := h4
  obtain ⟨m,hm,em⟩ := h5
  obtain ⟨n,hn,en⟩ := h6
  have once : [i,j,k,l,m,n].Nodup := by simp;grind (splits := 24)
  have fiveDistinct : [i,j,k,l,m].Nodup := by simp;grind (splits := 24)
  have cover : Required b.distances [i,j,k,l,m,n] := by
    intro a hit
    simp only [List.mem_cons,List.not_mem_nil,or_false] at hit
    rcases hit with rfl|rfl|rfl|rfl|rfl|rfl
    · exact hi.2
    · exact hj.2
    · exact hk.2
    · exact hl.2
    · exact hm.2
    · exact hn.2
  have limit := capacity b.right once cover
  have nonzero := pigeonhole fiveDistinct
  unfold charge at ei ej ek el em
  have high := five (a := width b i) (b := width b j) (c := width b k)
    (d := width b l) (e := width b m) (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
  have pos : 0 < slots 15 (width b n) := Nat.pow_pos (by decide)
  unfold width at high pos
  simp only [mass,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil] at limit
  omega

theorem missing (b : Books) : ∃ n ∈ List.range' 1 6, ¬Has b n := by
  apply Classical.byContradiction
  intro h
  have all (n : Nat) (yes : n ∈ List.range' 1 6) : Has b n :=
    Classical.byContradiction fun no => h ⟨n,yes,no⟩
  exact incompatible b (all 1 (by decide)) (all 2 (by decide)) (all 3 (by decide))
    (all 4 (by decide)) (all 5 (by decide)) (all 6 (by decide))

end RCompress.Deflate.Learned
