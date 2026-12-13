import RCompress.Spec.HoleEarly

namespace RCompress.Brotli.Write.Hole
open PrefixCode Run Wire

def required (ws : List Nat) := if width ws 0 = 0 then 38 else 33

variable {ws es : List Nat} {s : Nat} {ops : List Op} {a : Alphabet}

/-- The ordinary spelling with no repeat opcodes. -/
theorem plain (fit : Fits ws 15) (live : covered ws) (massive : mass 15 ws = 32768)
    (len : s+es.length ≤ 18) (filled : Aux.area es = 32) (skip : s ≤ 3)
    (built : complete 5 (placeLengths (List.replicate s 0 ++ es)) = some (.regular a))
    (on : Supported (.regular a) ops) (straight : ws = ops.map Op.symbol)
    (starts : Early ws → s = 0) :
    required ws ≤ 2+(fields es).length+(Run.encode (.regular a) ops).length+bill ws events := by
  have enough := width_pos (live 5 (by decide))
  have eight := (FlatCost.charge es).2
  have density := header_density es
  obtain ⟨bits,gap,⟨i,seen,big⟩,fewer⟩ := lower live massive
  have field j (used : j ∈ ws) :
      s ≤ clOrder.idxOf j ∧ clOrder.idxOf j < s+es.length := by
    have bound := fit.2 _ used
    rw [straight] at used
    obtain ⟨x,m,rfl⟩ := List.mem_map.mp used
    obtain ⟨_,_,eq⟩ := complete_inv built
    cases eq
    exact has_field (s := s) (es := es) (d := x.symbol) (on x m) (by omega)
  have front (zero : width ws 0 = 0) : 0 ∈ ws := by
    rw [width,List.getElem?_eq_getElem (by omega : 0 < ws.length),Option.getD_some] at zero
    rw [← zero];exact List.getElem_mem _
  have letters : ops.length = ws.length := by rw [straight,List.length_map]
  have cheap := Train.bits_per_command on
  by_cases early : Early ws
  · have e := starts early
    subst s
    obtain ⟨d,here,pos,small⟩ := early
    have high := List.mem_of_getElem? (width_spec (live i seen)).1
    have late : 2 ≤ clOrder.idxOf (width ws i) := by
      have ok : ∀ x : Fin 16, 3 ≤ x.val → 2 ≤ clOrder.idxOf x.val := by decide +kernel
      exact ok ⟨_,Nat.lt_succ_of_le (fit.2 _ high)⟩ big
    have sent := (field _ high).2
    rw [required]
    split
    next zero =>
      have slot : 4 < 0+es.length := (field _ (front zero)).2
      let ids := [0,d,width ws i]
      have unique : ids.Nodup := by simp [ids];omega
      have sub : ids ⊆ ops.map Op.symbol := by
        rw [← straight]
        intro j h
        simp [ids] at h
        rcases h with rfl|rfl|rfl
        · exact front zero
        · exact here
        · exact high
      have gain := premium len built on unique sub
      change 2*es.length + ops.length + 2*3 + _ ≤ _ at gain
      omega
    next => omega
  · obtain ⟨deep,count⟩ := large early live massive
    rw [required]
    split
    next zero =>
      by_cases plenty : 3 ≤ es.length
      · omega
      have slot : 4 < s+es.length := (field _ (front zero)).2
      have all j (h : j ∈ events) : 4 ≤ width ws j := by
        have pos := live j h
        have m := List.mem_of_getElem? (width_spec pos).1
        have non : ¬width ws j ≤ 2 := fun le => early ⟨_,m,pos,le⟩
        have hide := (field _ m).1
        by_cases three : width ws j = 3
        · rw [three] at hide;change s ≤ 2 at hide;omega
        · omega
      simp [events] at all
      rw [event_length];omega
    next => omega

end RCompress.Brotli.Write.Hole
