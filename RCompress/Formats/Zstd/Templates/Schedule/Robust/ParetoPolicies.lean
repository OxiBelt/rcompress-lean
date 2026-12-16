import RCompress.Formats.Zstd.Templates.Schedule.Robust.NoPenalty

namespace RCompress.Zstd.Templates.Schedule
open Huffman

namespace Robust

def Feasible (s : State) (js : List Job) (n r : Nat) :=
  ∃ ms, Route s js ms n ∧ Within s js ms n r

def Frontier (s : State) (js : List Job) (n r : Nat) :=
  Feasible s js n r ∧ ∀ k b, Feasible s js k b → k ≤ n → b ≤ r → k = n ∧ b = r

variable {s : State} {js : List Job} {n r : Nat}

theorem first (s : State) (js : List Job) :
    let a := constrained s js 0
    Frontier s js a.cost a.risk := by
  have ok := restrict s js 0
  refine ⟨⟨_,ok.run,ok.future⟩,?_⟩
  rintro k b ⟨m,run,h⟩ short safe
  have lo := (optimalAt s js).2 _ _ run
  have lim := ok.price
  have win := ok.best m k b run (Nat.le_trans short lim) h
  exact ⟨by omega,Nat.le_antisymm safe win⟩

theorem excluded (ok : Feasible s js n r) (cheap : n < (decideBatch s js).cost) :
    (constrained s js 0).risk ≤ r ∧ (decideBatch s js).risk < r := by
  obtain ⟨m,path,h⟩ := ok
  have low := (optimalAt _ _).2 _ _ path
  rw [decision] at cheap
  change n < paid s js at cheap
  unfold paid at cheap
  have strict : ¬ extraPrice (benefit s js) ≤ n-value s js := by omega
  have bound := cannot s js strict path (by omega) h
  rw [fallback] at bound
  dsimp only at bound
  rw [constrained,ite_eq_right (by omega),decision]
  refine ⟨bound,?_⟩
  change allowance (benefit s js) < r
  unfold extraPrice at strict
  split at strict
  next less =>
    rw [allowance]
    omega
  next => omega

theorem last (s : State) (js : List Job) :
    let a := decideBatch s js
    Frontier s js a.cost a.risk := by
  have ok := minimax s js
  refine ⟨⟨_,ok.1,ok.2.1⟩,?_⟩
  intro k b possible short safe
  have high : (decideBatch s js).cost ≤ k :=
    Nat.le_of_not_gt (fun cheap => (Nat.not_le_of_gt (excluded possible cheap).2) safe)
  obtain ⟨m,path,bound⟩ := possible
  exact ⟨Nat.le_antisymm short high,Nat.le_antisymm safe (ok.2.2 m k b path bound)⟩

theorem complete :
    Frontier s js n r ↔
      (n = (constrained s js 0).cost ∧ r = (constrained s js 0).risk) ∨
      (n = (decideBatch s js).cost ∧ r = (decideBatch s js).risk) := by
  constructor
  · rintro ⟨ok,best⟩
    by_cases cheap : n < (decideBatch s js).cost
    · have h := restrict s js 0
      have a := excluded ok cheap
      obtain ⟨m,path,_⟩ := ok
      have low := (optimalAt _ _).2 _ _ path
      have le := h.price
      obtain ⟨x,y⟩ := best _ _ (first s js).1 (by omega) a.1
      exact .inl ⟨x.symm,y.symm⟩
    · obtain ⟨m,path,cap⟩ := ok
      have low := (minimax s js).2.2 m _ _ path cap
      obtain ⟨x,y⟩ := best _ _ (last s js).1 (Nat.le_of_not_gt cheap) low
      exact .inr ⟨x.symm,y.symm⟩
  · rintro (⟨rfl,rfl⟩|⟨rfl,rfl⟩)
    · exact first _ _
    · exact last _ _

end Robust

end RCompress.Zstd.Templates.Schedule
