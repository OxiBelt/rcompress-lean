import RCompress.Experiments.RatioMatch

namespace RCompress.Zstd.Compact.Ratio

theorem advance (block : Bool → Block) (n : Nat) :
    copies block (n+1) = block false::copies block n := by
  rw [copies,List.replicate_succ,List.cons_append];rfl

theorem repeats {k : Nat} {r : Repeats} (ok : live r) (fit : 4 ≤ k) (n : Nat) :
    ∃ t, Execution .firstByte ctx (state r) (zeros k) (copies againBlock n)
      (zeros (3*(n+1))) t := by
  induction n generalizing k r with
  | zero =>
    have one := Execution.cons (again_ok ok fit true) (Execution.nil ..)
    rw [List.append_nil] at one
    exact ⟨_,one⟩
  | succ n ih =>
    have inv : live (invert r) := ⟨ok.2.2.1,ok.2.2.2,ok.1,ok.2.1⟩
    obtain ⟨t,next⟩ := ih inv (by omega : 4 ≤ k+3)
    rw [← zeros_append] at next
    have one := Execution.cons (again_ok ok fit false) next
    rw [zeros_append,show 3+3*(n+1) = 3*(n.succ+1) by omega] at one
    rw [advance]
    exact ⟨_,one⟩

theorem launch : AllowsPart .firstByte ctx noTracks [] history (zeros 4) noTracks := by
  exact .raw (.rle false 4 0) (by decide)

theorem full (n : Nat) :
    ∃ t, Execution .firstByte ctx noTracks [] (standard n) (zeros (10+3*n)) t := by
  have initial_ok : live (invert initial) := by unfold live;decide
  obtain ⟨t,exec⟩ := repeats initial_ok (by decide : 4 ≤ 4+3) n
  rw [← zeros_append] at exec
  have joined := Execution.cons launch (Execution.cons (begin_ok false) exec)
  rw [zeros_append,zeros_append,show 4+(3+3*(n+1)) = 10+3*n by omega] at joined
  exact ⟨_,joined⟩

theorem blank (n : Nat) (h : Bytes := []) :
    Execution .numeric ctx noTracks h (numeric n) [] noTracks := by
  induction n with
  | zero => exact .cons (silent_ok true h) (.nil ..)
  | succ n ih =>
    rw [numeric,advance]
    exact .cons (silent_ok false h) (by simpa)

end RCompress.Zstd.Compact.Ratio
