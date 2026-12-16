import RCompress.Formats.Zstd.Templates.Schedule.Robust.ZeroSaving

namespace RCompress.Zstd.Templates.Schedule
open Huffman

namespace Robust

theorem branches (s : State) (js : List Job) (b : Nat) :
    let q := withLimit s js b
    let f := benefit s js
    (q.marks = witness s js none ∧ q.cost = value s js) ∨
    (exitState s q.marks = peak f ∧ protect f < f (peak f) ∧
      q.cost = value s js+premium f ∧ q.cost = terminal s js (peak f)) := by
  rw [refinement,constrained]
  split
  next =>
    rw [decision]
    dsimp only
    by_cases choose : protect (benefit s js) < benefit s js (peak (benefit s js))
    · right
      simp only [robust,target,paid,extraPrice,ite_eq_left choose]
      have hot := witnessed s js (peak (benefit s js))
      obtain ⟨exit,_,run,price⟩ := reached hot (by omega)
      obtain ⟨_,path,eq⟩ := hot
      rw [exit,self,Nat.add_zero] at eq
      have low := (optimalAt _ _).2 _ _ run
      have same := unique run path
      refine ⟨exit,choose,trivial,?_⟩
      unfold premium
      omega
    · left
      simp only [robust,target,paid,extraPrice,ite_eq_right choose,Nat.add_zero]
      exact ⟨trivial,trivial⟩
  next => exact .inl ⟨rfl,rfl⟩

theorem present (s : State) (ms : List Mark) (ne : s ≠ none) : exitState s ms ≠ none := by
  induction ms generalizing s with
  | nil => exact ne
  | cons m ms ih => exact ih _ (by simp)

end Robust

end RCompress.Zstd.Templates.Schedule
