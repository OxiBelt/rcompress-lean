import RCompress.Formats.Deflate.Learned.LearnedTransitions

namespace RCompress.Deflate.Learned.Skyline
open LZ Wave Wave.Joint

def Shape (w d : Nat) := 0 < d ∧ (d < w ∨ d = anchor)

def increasingBook (d e : Nat) :=
  decide (Active Extreme.book d → Active Extreme.book e → d ≤ e →
    charge Extreme.book d ≤ charge Extreme.book e)

set_option maxRecDepth 8192 in
set_option maxHeartbeats 3000000 in
theorem sorted :
    (List.range 30).all (fun d => (List.range 30).all (increasingBook d)) := by
  decide +kernel

variable {w d e : Nat}

theorem ordered_fee (one : Live Extreme.book d) (two : Live Extreme.book e) (le : d ≤ e) :
    fee Extreme.book d ≤ fee Extreme.book e := by
  have yes := List.all_eq_true.mp (List.all_eq_true.mp sorted _
    (List.mem_range.mpr one.active.1)) _ (List.mem_range.mpr two.active.1)
  exact of_decide_eq_true yes one.active two.active (Wire.Band.find_mono _ le)

theorem available (hit : d ∈ choices w) : Shape w d := by
  rcases List.mem_append.mp hit with near|last
  · exact ⟨(live near).1.1,.inl (live near).2⟩
  · obtain rfl := List.mem_singleton.mp last
    exact ⟨far.1.1,.inr rfl⟩

theorem forced (sat : w ≤ 16385) (hit : d ∈ choices w)
    (shape : Shape w e) (ok : Live Extreme.book e)
    (better : Beats Extreme.book w e d) :
    fee Extreme.book d = fee Extreme.book e := by
  have old := (independent sat).1 _ hit
  have want := (available hit).2
  have possible := shape.2
  have le := better.2
  have upper : w ≤ anchor := Nat.le_trans sat (by decide)
  have step : d ≤ e := by omega
  exact Nat.le_antisymm (ordered_fee old ok step) better.1

theorem unique (sat : w ≤ 16385) : ((choices w).map (fee Extreme.book)).Nodup := by
  apply List.pairwise_map.mpr
  apply List.Pairwise.imp _ (independent sat).2
  intro i j apart same
  rcases Nat.le_total (min w i) (min w j) with le|le
  · exact apart.2 ⟨Nat.le_of_eq same.symm,le⟩
  · exact apart.1 ⟨Nat.le_of_eq same,le⟩

theorem least (wide : 0 < w) (sat : w ≤ 16385) {ds : List Nat}
    (cover : ∀ d ∈ choices w, ∃ e ∈ ds,
      Shape w e ∧ Live Extreme.book e ∧ Beats Extreme.book w e d) :
    slots w ≤ ds.length := by
  have sub : (choices w).map (fee Extreme.book) ⊆ ds.map (fee Extreme.book) := by
    intro p member
    obtain ⟨i,hit,rfl⟩ := List.mem_map.mp member
    obtain ⟨e,mem,shape,ok,le⟩ := cover i hit
    exact List.mem_map.mpr ⟨e,mem,(forced sat hit shape ok le).symm⟩
  have le := (unique sat).length_le_of_subset sub
  rwa [List.length_map,List.length_map,equality wide sat] at le

end RCompress.Deflate.Learned.Skyline
