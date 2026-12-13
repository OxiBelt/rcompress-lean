import RCompress.Spec.ChainOccurrence

namespace RCompress.Brotli.Run.Extreme
open Aux

variable {xs ys : List Nat} {n w d : Nat} {ops : List Op} {t : Repetition}

theorem separate (enough : n ≤ xs.count w) :
    ∃ ys, xs.Perm (List.replicate n w ++ ys) := by
  induction n generalizing xs with
  | zero => exact ⟨xs,List.Perm.refl _⟩
  | succ n ih =>
    have found := List.count_pos_iff.mp (by omega : 0 < xs.count w)
    obtain ⟨ys,p⟩ := ih (xs := xs.erase w) (by rw [List.count_erase_self];omega)
    rw [List.replicate_succ]
    exact ⟨ys,(List.perm_cons_erase found).trans (p.cons w)⟩

theorem sameMass (p : xs.Perm ys) : mass 15 xs = mass 15 ys := by
  induction p with
  | nil => rfl
  | cons _ _ ih => exact congrArg (fun n => cost 15 _ + n) ih
  | swap x y t => simp only [mass,List.map_cons,List.sum_cons];omega
  | trans _ _ ih jh => exact ih.trans jh

set_option maxHeartbeats 6000000 in
theorem noPair (a b w : Nat) (ha : a ≤ 15) (hb : b ≤ 15) (pos : 0 < w) (hw : w ≤ 15) :
    344*cost 15 w + (cost 15 a + cost 15 b) ≠ 32768 := by
  have all : ∀ w a b : Fin 16, 0 < w.val →
      344*cost 15 w + (cost 15 a + cost 15 b) ≠ 32768 := by decide +kernel
  exact all ⟨w,by omega⟩ ⟨a,by omega⟩ ⟨b,by omega⟩ pos

theorem threeMore (fit : ∀ a ∈ xs, a ≤ 15) (pos : 0 < w) (bound : w ≤ 15)
    (full : 344*cost 15 w + mass 15 xs = 32768) : 3 ≤ xs.length := by
  match xs with
  | [] => exact False.elim (noPair 0 0 w (by decide) (by decide) pos bound full)
  | [a] => exact False.elim (noPair a 0 w (fit _ (by simp)) (by decide) pos bound full)
  | [a,b] => exact False.elim (noPair a b w (fit _ (by simp)) (fit _ (by simp)) pos bound full)
  | _::_::_::_ => simp

theorem alphabetFloor (valid : Input n xs) (prog : Expands {} ops xs t)
    (zero : Contains ops 0 4) (other : Contains ops w 5) (pos : 0 < w) : 934 ≤ xs.length := by
  obtain ⟨_,zeroCount⟩ := counted zero prog
  obtain ⟨small,repeatCount⟩ := counted other prog
  have zs : 587 ≤ xs.count 0 := zeroCount
  rw [tag,ite_eq_right (Nat.ne_of_gt pos)] at repeatCount
  have cost4 : capacity (radix 16) 4 = 342 := by decide +kernel
  rw [cost4] at repeatCount
  have hits : 344 ≤ xs.count w := by
    by_cases base : w = 8
    · subst w
      obtain ⟨rest,p⟩ := separate (show 343 ≤ xs.count 8 by omega)
      have eq := valid.full
      rw [← mass_eq valid.bound,sameMass p,mass_replicate,show cost 15 8 = 128 from rfl] at eq
      omega
    · rw [ite_eq_right (by omega : ¬(w = 0 ∨ w = 8))] at repeatCount
      exact repeatCount
  obtain ⟨tail,p⟩ := separate zs
  have available : 344 ≤ tail.count w := by
    rw [p.count_eq w,List.count_append,List.count_replicate] at hits
    simp only [beq_iff_eq,Nat.ne_of_lt pos,↓reduceIte,Nat.zero_add] at hits
    exact hits
  obtain ⟨rest,h⟩ := separate available
  have ok : ∀ i ∈ rest, i ≤ 15 := fun i mem => valid.bound i
    (p.mem_iff.mpr (List.mem_append_right _ (h.mem_iff.mpr (List.mem_append_right _ mem))))
  have eq := valid.full
  rw [← mass_eq valid.bound,sameMass p,mass_replicate,sameMass h,mass_replicate,
    show cost 15 0 = 0 from rfl,Nat.mul_zero,Nat.zero_add] at eq
  have := threeMore ok pos small eq
  rw [p.length_eq,List.length_append,List.length_replicate,h.length_eq,List.length_append,
    List.length_replicate]
  omega

end RCompress.Brotli.Run.Extreme
