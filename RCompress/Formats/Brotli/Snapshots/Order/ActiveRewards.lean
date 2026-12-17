import RCompress.Formats.Brotli.Snapshots.Order.WidthSum
import RCompress.Formats.Brotli.Snapshots.Order.RewardBound

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

structure Summary where
  count : Nat
  pages : List Nat

@[noinline] def summarize (n : Nat) (ps : Sample) : Summary := ⟨n,ps.map key⟩

def Summary.gain (s : Summary) (m : Nat) :=
  if active s.count m then s.pages.countP (fun v => contains v m) else 0

theorem charge (s : Summary) (m : Nat) : s.gain m ≤ s.pages.length := by
  unfold Summary.gain
  split
  · exact List.countP_le_length
  · exact Nat.zero_le _

theorem compiled (n : Nat) (ps : Sample) : (summarize n ps).gain = reward n ps := by
  funext m
  induction ps with
  | nil => simp [Summary.gain,summarize,reward]
  | cons xs ps ih =>
    by_cases h : active n m
    · simp only [Summary.gain,summarize,reward,h,Bool.true_and,↓reduceIte,
        List.map_cons,List.countP_cons,List.sum_cons,sparse] at ih ⊢
      rw [ih,Nat.add_comm]
    · simp [Summary.gain,summarize,reward,h,sparse] at ih ⊢
      exact ih

theorem small {n : Nat} {ps : Sample} (h : ps.length < 2^24) :
    Bounded (summarize n ps).gain n (2^24-1) := by
  intro m _
  have le := charge (summarize n ps) m
  simp only [summarize,List.length_map] at le
  exact Nat.le_trans le (by omega)

theorem compatible (n : Nat) (ps : Sample) (m : Nat) :
    reward n ps m ≤ ps.length := by
  rw [←compiled]
  simpa [summarize] using charge (summarize n ps) m

end Pages

end RCompress.Brotli.Snapshots.OrderDP
