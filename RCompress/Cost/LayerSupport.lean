import RCompress.Algorithms.Saturated

namespace RCompress.Marginal
open Deflate.Splice.EditBudget (spectrum)

def Layers.values (s : Layers) :=
  List.replicate s.g9 9 ++ List.replicate (s.g8-s.g9) 8 ++
  List.replicate (s.g7-s.g8) 7 ++ List.replicate (s.g4-s.g7) 4 ++
  List.replicate (s.g2-s.g4) 2 ++ List.replicate (s.g1-s.g2) 1

theorem Layers.supported (s : Layers) : Domain s.values := by
  intro g mem
  simp only [values,List.mem_append,List.mem_replicate] at mem
  simp [spectrum];omega

theorem Layers.length {s : Layers} {cap : Nat} (ordered : s.Legal cap) :
    s.values.length = s.g1 := by
  unfold Legal at ordered
  simp only [values,List.length_append,List.length_replicate];omega

theorem Layers.realized {s : Layers} {cap : Nat} (ok : s.Legal cap) :
    layers cap s.values = s := by
  cases s
  simp only [Legal] at ok
  simp (config := {decide := true}) only [layers,values,above,List.countP_append,
    List.countP_replicate,↓reduceIte,Layers.mk.injEq]
  omega

theorem attainableLayers {cap : Nat} (s : Layers) :
    s.Legal cap ↔ ∃ xs : List Nat, Domain xs ∧ xs.length ≤ cap ∧ layers cap xs = s := by
  constructor
  · intro ok
    exact ⟨_,s.supported,by rw [s.length ok];exact ok.1,s.realized ok⟩
  · rintro ⟨_,_,_,rfl⟩;exact ordered ..

theorem capQueries {cap : Nat} {s t : Layers} (a : s.Legal cap) (b : t.Legal cap) :
    (∀ k ≤ cap, s.query k = t.query k) ↔ s = t := by
  refine ⟨fun eq => ?_,fun same k _ => by rw [same]⟩
  have shared (k : Nat) (le : k ≤ cap) :
      optimum s.values k = optimum t.values k := by
    rw [← price s.supported le,← price t.supported le,s.realized a,t.realized b,eq k le]
  exact (s.realized a).symm.trans (((sufficient s.supported t.supported cap).mpr shared).trans (t.realized b))

end RCompress.Marginal
