import RCompress.Formats.Zstd.Templates.Schedule.BoundaryPrice

namespace RCompress.Zstd.Templates.Schedule
open Huffman

namespace Robust

def due (s : State) : State → Nat
  | none => 0
  | some a => charge s a

theorem due_eq (s t : State) : due s t = if s = t then 0 else credit t := by
  cases t with
  | none => simp [credit,due]
  | some a => rfl

theorem self (s : State) : due s s = 0 := by rw [due_eq,ite_eq_left rfl]

theorem toll (s t : State) : due s t ≤ credit t := by
  rw [due_eq];split <;> omega

theorem dual (s t : State) :
    due s t + credit s = due t s + credit t := by
  by_cases eq : s = t
  · subst s;rfl
  rw [due_eq,due_eq,ite_eq_right eq,ite_eq_right (Ne.symm eq),Nat.add_comm]

theorem transferValue (s t : State) (js : List Job) :
    value s js ≤ value t js + due s t := by
  by_cases eq : s = t
  · subst t;rw [self,Nat.add_zero];exact Nat.le_refl _
  obtain ⟨k,path,le⟩ := move (optimalAt t js).1 s
  rw [due_eq,ite_eq_right eq]
  exact Nat.le_trans ((optimalAt s js).2 _ _ path) le

theorem absent (s : State) (js : List Job) : value s js ≤ value none js :=
  Nat.le_trans (transferValue s none js) (Nat.le_refl _)

end Robust

end RCompress.Zstd.Templates.Schedule
