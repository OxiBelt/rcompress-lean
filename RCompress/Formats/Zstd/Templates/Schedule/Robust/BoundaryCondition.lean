import RCompress.Formats.Zstd.Templates.Schedule.Robust.DualPath

namespace RCompress.Zstd.Templates.Schedule
open Huffman

namespace Robust

def unpad (ms : List Mark) :=
  ms.filterMap (fun m => if m.remaining = 0 then none else some {m with remaining := m.remaining-1})

variable {s : State} {ms ns : List Mark} {js : List Job} {j : Job} {n : Nat}

theorem removeLast (h : Route s [j] ns n) (ms : List Mark) :
    unpad (translate 1 ms ++ ns) = ms := by
  induction ms with
  | nil =>
    cases h with
    | keep tail => cases tail;rfl
    | use _ tail => cases tail;rfl
  | cons m ms ih =>
    obtain ⟨i,a⟩ := m
    rw [translate_cons,List.cons_append,unpad,List.filterMap_cons]
    simp only [Nat.add_eq_zero_iff,Nat.one_ne_zero,and_false,↓reduceIte,Nat.add_sub_cancel]
    exact congrArg (List.cons ⟨i,a⟩) ih

theorem candidate (h : Route s js ms n) (ks : List Job) :
    value s (js++ks) ≤ n+value (exitState s ms) ks :=
  (optimalAt _ _).2 _ _ (link h (optimalAt _ _).1)

theorem splitBest (s : State) (js ks : List Job) :
    ∃ ms n, Route s js ms n ∧
      value s (js++ks) = n+value (exitState s ms) ks ∧
      ∃ rest, decisionAt s (js++ks) = translate ks.length ms ++ rest ∧
        Route (exitState s ms) ks rest (value (exitState s ms) ks) := by
  obtain ⟨l,r,i,j,left,right,marks,total⟩ := separate (optimalAt s (js++ks)).1
  have a := candidate left ks
  have b := (optimalAt _ _).2 _ _ right
  have e : value (exitState s l) ks = j := by omega
  exact ⟨_,_,left,by omega,r,marks,e.symm ▸ right⟩

theorem shortened (s : State) (js : List Job) (j : Job) :
    let ms := unpad (decisionAt s (js++[j]))
    ∃ n, Route s js ms n ∧ value s (js++[j]) = n + value (exitState s ms) [j] := by
  obtain ⟨ms,n,h,eq,rest,e,path⟩ := splitBest s js [j]
  dsimp only
  rw [e,List.length_singleton,removeLast path]
  exact ⟨n,h,eq⟩

end Robust

end RCompress.Zstd.Templates.Schedule
