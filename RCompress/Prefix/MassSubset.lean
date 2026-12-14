import RCompress.Prefix.Complete
import RCompress.Prefix.Book

namespace RCompress.PrefixCode

def scaledUnit (b i : Nat) := if i = 0 then 0 else 2^(b-i)

theorem mass_sum {xs : List Nat} {b : Nat} (bounds : ∀ i ∈ xs, i ≤ b) :
    (xs.map (scaledUnit b)).sum = used xs b := by
  induction xs with
  | nil =>
    clear bounds
    have zero : used [] b = 0 := by induction b <;> simp [used, *]
    exact zero.symm
  | cons x xs ih =>
    obtain ⟨le,tail⟩ := List.forall_mem_cons.mp bounds
    rw [List.map_cons,List.sum_cons,ih tail,PM.contribution]
    unfold scaledUnit;split <;> split <;> omega

theorem subset_sum {α : Type} (fee : α → Nat) {xs ys : List α}
    (once : xs.Nodup) (sub : xs ⊆ ys) :
    (xs.map fee).sum ≤ (ys.map fee).sum := by
  induction xs generalizing ys with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    obtain ⟨a,b,rfl⟩ := List.mem_iff_append.mp (sub List.mem_cons_self)
    obtain ⟨fresh,tail⟩ := List.nodup_cons.mp once
    have rest : xs ⊆ a++b := by
      intro z mem
      have found := sub (List.mem_cons_of_mem _ mem)
      have ne : z ≠ x := by intro e;subst z;contradiction
      simpa only [List.mem_append,List.mem_cons,ne,false_or] using found
    have le := ih tail rest
    simp only [List.map_append,List.sum_append,List.map_cons,List.sum_cons] at le ⊢
    omega

theorem portion {ws members : List Nat} {b : Nat} (ok : Fits ws b)
    (once : members.Nodup) (limit : ∀ i ∈ members, i < ws.length) :
    (members.map (fun i => scaledUnit b (width ws i))).sum ≤ 2^b := by
  have list : (List.range ws.length).map (width ws) = ws := by
    apply List.ext_getElem
    · simp
    intro i left right
    rw [List.getElem_map,List.getElem_range,width,List.getElem?_eq_getElem right]
    rfl
  have all : members ⊆ List.range ws.length :=
    fun i h => List.mem_range.mpr (limit i h)
  have le := subset_sum ((scaledUnit b) ∘ (width ws)) once all
  rw [← List.map_map (f := width ws) (l := List.range ws.length),list,mass_sum ok.2] at le
  exact Nat.le_trans le ok.1

end RCompress.PrefixCode
