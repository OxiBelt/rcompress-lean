import RCompress.Formats.Deflate.Learned.LearnedStarts

namespace RCompress.Deflate.Learned.Skyline
open LZ Wave Wave.Joint RCompress.Deflate.Dynamic

def anchor := 24576
def choices (w : Nat) := starting w ++ [anchor]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 2000000 in
theorem price_order :
    Extreme.distances.Pairwise
      (fun x y => x < y ∧ fee Extreme.book x < fee Extreme.book y) := by
  decide +kernel

set_option maxRecDepth 8192 in
theorem near_bound :
    Extreme.distances.all (fun d =>
      decide (d < 16385 → fee Extreme.book d < 28)) := by decide +kernel

theorem far : Live Extreme.book anchor ∧ fee Extreme.book anchor = 28 := by
  decide +kernel

variable {w : Nat}

theorem live {d : Nat} (hit : d ∈ starting w) :
    Live Extreme.book d ∧ d < w := by
  obtain ⟨mem,low⟩ := List.mem_filter.mp hit
  obtain ⟨pos,cap,ok⟩ := of_decide_eq_true (List.all_eq_true.mp Extreme.active.1 _ mem)
  exact ⟨⟨pos,by omega,ok.2⟩,of_decide_eq_true low⟩

theorem independent (sat : w ≤ 16385) : Distinct Extreme.book w (choices w) := by
  constructor
  · intro d hit
    rcases List.mem_append.mp hit with small|endAt
    · exact (live small).1
    · obtain rfl := List.mem_singleton.mp endAt
      exact far.1
  · rw [choices,List.pairwise_append]
    refine ⟨?_,by simp,?_⟩
    · have pair := price_order.filter (fun i => decide (i < w))
      refine List.Pairwise.imp_of_mem (p := pair) ?_
      intro d e a c ord
      have hi := (live c).2
      change ¬Beats Extreme.book w d e ∧ ¬Beats Extreme.book w e d
      unfold Beats
      omega
    · intro d hit e last
      obtain rfl := List.mem_singleton.mp last
      have cap := (live hit).2
      have low := of_decide_eq_true
        (List.all_eq_true.mp near_bound _ (List.mem_filter.mp hit).1) (by omega)
      have large : w ≤ anchor := Nat.le_trans sat (by decide)
      have high := far.2
      change ¬Beats Extreme.book w d anchor ∧ ¬Beats Extreme.book w anchor d
      unfold Beats
      omega

theorem equality (wide : 0 < w) (sat : w ≤ 16385) : (choices w).length = slots w := by
  have h := near_size wide sat
  rw [choices,List.length_append,List.length_singleton,h.1,slots]
  omega

theorem sharp (wide : 0 < w) (sat : w ≤ 16385) :
    (∀ b ds, Distinct b w ds → ds.length ≤ slots w) ∧
    ∃ b ds, Distinct b w ds ∧ ds.length = slots w :=
  ⟨fun _ _ ok => enough ok,Extreme.book,choices w,independent sat,equality wide sat⟩

end RCompress.Deflate.Learned.Skyline
