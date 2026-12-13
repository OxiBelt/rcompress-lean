import RCompress.Formats.Brotli.AuxWriter

namespace RCompress.Brotli.Limit
open Wire Run Run.Aux

def loss (es : List Nat) := 4*es.length - (fields es).length

theorem per {x : Nat} (ok : x < 6) :
    (putSmall x).length ≤ 4 ∧
    (3 ≤ (putSmall x).length →
      slot x = 1+7*(4-(putSmall x).length)+15*(if x = 1 then 1 else 0)) := by
  have all : ∀ i : Fin 6, (putSmall i).length ≤ 4 ∧
      (3 ≤ (putSmall i).length →
        slot i = 1+7*(4-(putSmall i).length)+15*(if i.val = 1 then 1 else 0)) := by
    decide +kernel
  exact all ⟨x,ok⟩

theorem extreme {es : List Nat} (bounds : Small es) :
    (fields es).length ≤ 4*es.length ∧
    (loss es ≤ 1 → ∃ n, area es = es.length + 7*loss es + 15*n) := by
  induction es with
  | nil => exact ⟨Nat.le_refl _,fun _ => ⟨0,rfl⟩⟩
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp bounds
    obtain ⟨upper,expensive⟩ := ih tail
    obtain ⟨le,rate⟩ := per head
    have size : (fields (x::xs)).length = (putSmall x).length+(fields xs).length :=
      List.length_append
    rw [size,List.length_cons]
    refine ⟨by omega,?_⟩
    intro low
    have eq : loss (x::xs) = (4-(putSmall x).length)+loss xs := by
      unfold loss;rw [size,List.length_cons];omega
    obtain ⟨n,bill⟩ := expensive (by omega)
    have step := rate (by omega)
    refine ⟨n + if x = 1 then 1 else 0,?_⟩
    rw [area_cons];omega

theorem seventy {es : List Nat} (bounds : Small es) (fit : es.length ≤ 18)
    (kraft : area es = 32) : (fields es).length ≤ 70 := by
  obtain ⟨upper,extreme⟩ := extreme bounds
  by_cases costly : 71 ≤ (fields es).length
  · have l : loss es ≤ 1 := by unfold loss;omega
    obtain ⟨n,h⟩ := extreme l
    omega
  · omega

end RCompress.Brotli.Limit
