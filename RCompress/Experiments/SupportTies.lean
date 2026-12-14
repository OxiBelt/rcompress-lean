import RCompress.Prefix.StrictSupport

namespace RCompress.PrefixCode.PM.Test

theorem both (m : Nat) :
    Covers [m+1,m+1] [1,2,2] := by
  intro i hit
  have le := width_pos hit
  change i < 2 at le
  obtain rfl|rfl : i = 0 ∨ i = 1 := by omega
  all_goals decide

theorem tight (m : Nat) :
    pathCost [m+1,m+1] (sparse [m+1,m+1] 2) + (m+1) = pathCost [m+1,m+1] [1,2,2] := by
  have many : (active [m+1,m+1]).length = 2 := by simp [active]
  have upper := penalty (b := 2) (ws := [m+1,m+1]) (i := 2)
    (by decide) (by rw [many];decide) (by omega) (by decide) (both m)
    (by rfl) (by decide) (m := m+1) (by simp [active])
  have pos := sparse_ok (weights := [m+1,m+1]) (by decide : 0 < 2) (by rw [many];decide)
  let ls := sparse [m+1,m+1] 2
  have f : 0 < width ls 0 := (pos.support _).mpr (by simp [width])
  have g : 0 < width ls 1 := (pos.support _).mpr (by simp [width])
  have size : ls.length = 2 := pos.size
  change pathCost _ ls + _ = _
  refine Nat.le_antisymm upper ?_
  have form : ∃ a c, ls = [a,c] := by
    cases eq : ls with
    | nil => rw [eq] at size;contradiction
    | cons a as =>
      rw [eq] at size
      obtain ⟨c,e⟩ := List.length_eq_one_iff.mp (Nat.succ.inj size)
      exact ⟨a,c,by rw [e]⟩
  obtain ⟨a,c,shape⟩ := form
  rw [shape] at f g ⊢
  simp only [width,List.getElem?_cons_zero,List.getElem?_cons_succ,Option.getD_some] at f g
  have lo := Nat.mul_le_mul_left (m+1) f
  have hi := Nat.mul_le_mul_left (m+1) g
  simp [pathCost];omega

theorem singleton (m : Nat) :
    Fits [1,1] 2 ∧ 0 < width [1,1] 1 ∧ width [m+1] 1 = 0 ∧
      pathCost [m+1] (sparse [m+1] 2) = pathCost [m+1] [1,1] := by
  exact ⟨by decide,by decide,rfl,by simp [sparse,active,dense,insertZeros,pathCost]⟩

end RCompress.PrefixCode.PM.Test
