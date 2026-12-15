import RCompress.Algorithms.Waves.ShortcutLimit

namespace RCompress.LZ.Wave.Rebase.Bounds

open Shortcut

/-- The operands visible to a scheduler restricted to widths ≤ w. -/
def view (w n d cap : Nat) := (copy cap d n).map (clip w)

def anchor (w n d cap : Nat) := max d (min (need w n d) (cap/d*d))

def nextChange (w n d cap stop : Nat) :=
  if cap < need w n d then min stop (seedDistance d cap) else stop

variable {d w n c y stop : Nat}

theorem previous (pos : 0 < d) (room : d ≤ c) : ceiling c d = c/d*d := by
  have hit := (Nat.le_div_iff_mul_le pos).mpr (show 1*d ≤ c by omega)
  exact Nat.max_eq_right (Nat.le_mul_of_pos_left _ hit)

theorem lane {i : Nat} (lt : i < n) :
    (view w n d c)[i]? = some (.back (min w (offset c d i))) := by
  rw [view,copy,List.getElem?_map,List.getElem?_map,List.getElem?_range lt]
  rfl

theorem before (pos : 0 < d) (a b : Nat) :
    a < seedDistance d b ↔ a/d*d ≤ b := by
  rw [seedDistance,← Nat.div_lt_iff_lt_mul pos,Nat.lt_succ_iff,Nat.le_div_iff_mul_le pos]

/-- If the next multiple is crossed before saturation, the first
    lane of the next period witnesses a strict change in view. -/
theorem jump (pos : 0 < d) (room : d ≤ c) (openEnd : c < need w n d)
    (new : seedDistance d c ≤ y) : view w n d c ≠ view w n d y := by
  have shorter : ceiling c d < min w n := by
    rw [← Nat.not_le,fit pos]
    exact Nat.not_le_of_lt openEnd
  rw [previous pos room] at shorter
  let i := c/d*d
  have lt : i < n := Nat.lt_of_lt_of_le shorter (Nat.min_le_right ..)
  have width : i < w := Nat.lt_of_lt_of_le shorter (Nat.min_le_left ..)
  have lower : i < seedDistance d i := (direct_bound pos _).1
  have clear : i < ceiling y d := by
    have h := Nat.mul_le_mul_right d ((Nat.le_div_iff_mul_le pos).mpr
      (show (c/d+1)*d ≤ y from new))
    rw [Nat.succ_mul] at h
    unfold i ceiling;omega
  intro eq
  have same := congrArg (fun xs : List Op => xs[i]?) eq
  rw [lane lt,lane lt,whole,whole,previous pos room] at same
  have imp := Op.back.inj (Option.some.inj same)
  change min w (min i _) = _ at imp
  omega

theorem ordered (pos : 0 < d) (room : d ≤ c) (le : c ≤ y) :
    view w n d c = view w n d y ↔ need w n d ≤ c ∨ y < seedDistance d c := by
  constructor
  · intro eq
    by_cases live : c < need w n d
    · exact .inr (Nat.lt_of_not_ge fun h => jump pos room live h eq)
    · exact .inl (Nat.le_of_not_gt live)
  · rintro (sat|short)
    · exact copyStable sat (Nat.le_trans sat le)
    · have h : y/d = c/d := Nat.le_antisymm
        ((Nat.le_div_iff_mul_le pos).mpr ((before pos _ _).mp short)) (Nat.div_le_div_right le)
      simp only [view,copy,offset,periods,h]

end RCompress.LZ.Wave.Rebase.Bounds

namespace RCompress.LZ.Wave.Rebase.Bounds
open Shortcut

variable {d w n c y stop : Nat}

theorem contained (pos : 0 < d) (room : d ≤ c) (lt : c < stop) :
    d ≤ anchor w n d c ∧ anchor w n d c ≤ c ∧
    c < nextChange w n d c stop ∧ nextChange w n d c stop ≤ stop := by
  have rounded := Nat.div_mul_le_self c d
  have later := (direct_bound pos c).1
  unfold anchor nextChange;split <;> omega

theorem interval (pos : 0 < d) (room : d ≤ c) (other : d ≤ y) (lt : y < stop) :
    view w n d c = view w n d y ↔
      anchor w n d c ≤ y ∧ y < nextChange w n d c stop := by
  by_cases le : c ≤ y
  · rw [ordered pos room le]
    have := Nat.div_mul_le_self c d
    unfold anchor nextChange;split <;> omega
  · rw [eq_comm,ordered pos other (by omega),before pos]
    have later := (direct_bound pos c).1
    unfold anchor nextChange;split <;> omega

theorem representative (pos : 0 < d) (room : d ≤ c) :
    view w n d c = view w n d (anchor w n d c) := by
  have ⟨ok,le,lt,_⟩ := contained (n := n) (w := w) pos room (Nat.lt_succ_self c)
  exact (interval pos room ok (Nat.lt_succ_of_le le)).mpr ⟨Nat.le_refl _,Nat.lt_of_le_of_lt le lt⟩

theorem least (pos : 0 < d) (room : d ≤ c) (other : d ≤ y)
    (eq : view w n d c = view w n d y) : anchor w n d c ≤ y :=
  ((interval pos room other (Nat.lt_succ_self _)).mp eq).1

theorem same (pos : 0 < d) (room : d ≤ c) (other : d ≤ y) :
    view w n d c = view w n d y ↔ anchor w n d c = anchor w n d y := by
  constructor
  · intro eq
    exact Nat.le_antisymm
      (least pos room (Nat.le_max_left ..) (eq.trans (representative pos other)))
      (least pos other (Nat.le_max_left ..) (eq.symm.trans (representative pos room)))
  · intro eq
    exact (representative pos room).trans (eq ▸ (representative pos other).symm)

end RCompress.LZ.Wave.Rebase.Bounds

namespace RCompress.LZ.Wave.Rebase.Bounds
open Shortcut

def classes (w n d : Nat) := (min w n-1)/d+1

variable {w n d c : Nat}

theorem index (pos : 0 < d) (room : d ≤ c) :
    anchor w n d c = min (classes w n d) (c/d) * d := by
  have live : 1 ≤ c/d := (Nat.le_div_iff_mul_le pos).mpr (by omega)
  have large := Nat.le_mul_of_pos_left d live
  rw [anchor,need,classes]
  split
  next small =>
    rw [Nat.div_eq_of_lt (by omega : min w n-1 < d),Nat.zero_add,
      Nat.min_eq_left live,Nat.one_mul];omega
  next =>
    have lower := Nat.le_mul_of_pos_left d (Nat.succ_pos ((min w n-1)/d))
    rw [seedDistance]
    by_cases le : (min w n-1)/d+1 ≤ c/d
    · have := Nat.mul_le_mul_right d le
      rw [Nat.min_eq_left le,Nat.min_eq_left this,Nat.max_eq_right lower]
    · have h := Nat.le_of_not_ge le
      have := Nat.mul_le_mul_right d h
      rw [Nat.min_eq_right h,Nat.min_eq_right this,Nat.max_eq_right large]

theorem spectrum (pos : 0 < d) (a : Nat) :
    (∃ c, d ≤ c ∧ anchor w n d c = a) ↔
      ∃ k, 1 ≤ k ∧ k ≤ classes w n d ∧ k*d = a := by
  constructor
  · rintro ⟨c,room,rfl⟩
    have live : 1 ≤ c/d := (Nat.le_div_iff_mul_le pos).mpr (by omega)
    exact ⟨_,Nat.le_min.mpr ⟨Nat.succ_pos _,live⟩,Nat.min_le_left ..,(index pos room).symm⟩
  · rintro ⟨k,live,cap,rfl⟩
    have room := Nat.le_mul_of_pos_left d live
    exact ⟨_,room,by rw [index pos room,Nat.mul_div_cancel _ pos,Nat.min_eq_right cap]⟩

end RCompress.LZ.Wave.Rebase.Bounds
