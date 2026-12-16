import RCompress.Formats.Zstd.Templates.Schedule.PriceInduction

namespace RCompress.Zstd.Templates.Schedule
open Huffman

def Optimum (s : State) (js : List Job) (marks : List Mark) (n : Nat) :=
  Route s js marks n ∧ ∀ ms k, Route s js ms k → n ≤ k

def price (f : Profile) (s : State) (js : List Job) := baseline js-(f.best s).saved

theorem optimal {f : Profile} {js : List Job} (h : Exact f js) (s : State) :
    Optimum s js (f.best s).marks (price f s js) ∧
    price f s js + (f.best s).saved = baseline js := by
  obtain ⟨n,path,bound⟩ := h.sound s
  have lower := h.lower _ _ _ path
  have eq : price f s js = n := by unfold price;omega
  rw [eq]
  refine ⟨⟨path,?_⟩,by omega⟩
  intro ms k alt
  have := h.lower _ _ _ alt
  omega

theorem solvePrice (s : State) (js : List Job) :
    Optimum s js ((solve js).best s).marks (price (solve js) s js) :=
  (optimal (exactSolve js) s).1

theorem exactCredit (s : State) (js : List Job) :
    price (solve js) s js ≤ price (solve js) none js ∧
    price (solve js) none js ≤ price (solve js) s js + credit s := by
  have a := (optimal (exactSolve js) s).2
  have b := (optimal (exactSolve js) none).2
  rw [Profile.best] at b
  have := fallback (solve js) s
  have := range (exactSolve js) s
  omega

end RCompress.Zstd.Templates.Schedule
