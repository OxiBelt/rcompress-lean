import RCompress.Algorithms.RunLines

namespace RCompress.Deflate.Describe.Number

def proposals (p : Prices) (w : Nat) (seed : Bool) (n t : Nat) :=
  ((lanes p w seed n t).map fun l => l.solve p w n).filter (fun z => decide (Legal p w seed n z))

def solveAt (p : Prices) (w : Nat) (seed : Bool) (n t : Nat) :=
  (proposals p w seed n t).minOn? (bill p w)

variable {p : Prices} {w n t : Nat} {seed : Bool} {c : Counts}

theorem six (p : Prices) (w : Nat) (seed : Bool) (n t : Nat) :
    (proposals p w seed n t).length ≤ 6 := by
  apply Nat.le_trans (List.length_filter_le ..)
  rw [List.length_map]
  exact few ..

theorem proposal (mem : c ∈ proposals p w seed n t) : Legal p w seed n c ∧ c.t = t := by
  obtain ⟨mapped,ok⟩ := List.mem_filter.mp mem
  obtain ⟨l,known,rfl⟩ := List.mem_map.mp mapped
  exact ⟨of_decide_eq_true ok,(lane_start known).2⟩

theorem covers_at (ok : Legal p w seed n c) :
    ∃ y ∈ proposals p w seed n c.t, bill p w y ≤ bill p w c := by
  obtain ⟨valid,small,cost,_,fixed⟩ := normalize ok
  obtain ⟨l,mem,z,eq⟩ := representation valid small
  rw [fixed] at mem
  rw [← eq] at valid cost
  obtain ⟨legal,le⟩ := lane_min (lane_start mem).1 valid
  exact ⟨_,List.mem_filter.mpr ⟨List.mem_map.mpr ⟨l,mem,rfl⟩,decide_eq_true legal⟩,
    Nat.le_trans le cost⟩

theorem optimal_at (ok : Legal p w seed n c) :
    ∃ v, solveAt p w seed n c.t = some v ∧ bill p w v ≤ bill p w c := by
  obtain ⟨_,mem,le⟩ := covers_at ok
  exact ⟨_,List.minOn?_eq_some_minOn (List.ne_nil_of_mem mem),
    Nat.le_trans (List.apply_minOn_le_of_mem mem) le⟩

theorem found (hit : solveAt p w seed n t = some c) : Legal p w seed n c ∧ c.t = t :=
  proposal (List.minOn?_mem hit)

theorem impossible (p : Prices) (w : Nat) (seed : Bool) (n t : Nat) :
    solveAt p w seed n t = none ↔ ¬∃ c, Legal p w seed n c ∧ c.t = t := by
  constructor
  · rintro miss ⟨c,ok,rfl⟩
    obtain ⟨_,hit,_⟩ := optimal_at ok
    rw [miss] at hit;contradiction
  · intro no
    cases hit : solveAt p w seed n t with
    | none => rfl
    | some c => exact False.elim (no ⟨_,found hit⟩)

end RCompress.Deflate.Describe.Number
