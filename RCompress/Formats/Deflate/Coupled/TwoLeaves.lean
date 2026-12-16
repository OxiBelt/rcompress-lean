import RCompress.Formats.Deflate.Coupled.CommandBarrier

import RCompress.Prefix.MassSubset

namespace RCompress.Deflate.Coupled
open RCompress.Deflate.Dynamic Wire PrefixCode

variable {ws : List Nat} {i j k d : Nat}

theorem exhaust (fits : Fits ws d) (pos : 0 < d) (one : width ws i = 1)
    (two : width ws j = 1) (diff : i ≠ j) (first : k ≠ i) (last : k ≠ j) :
    width ws k = 0 := by
  apply Classical.byContradiction
  intro active
  have hi := width_pos (Nat.pos_of_ne_zero active)
  have a : i < ws.length := width_pos (by rw [one];decide)
  have b : j < ws.length := width_pos (by rw [two];decide)
  have distinct : [i,j,k].Nodup := by simp [diff,Ne.symm first,Ne.symm last]
  have all : ∀ x ∈ [i,j,k], x < ws.length := by simp [a,b,hi]
  have cap := portion fits distinct all
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,one,two,
    scaledUnit,Nat.add_zero,ite_eq_right (by decide : (1:Nat) ≠ 0),ite_eq_right active] at cap
  have full : 2^(d-1)*2 = 2^d := by
    rw [← Nat.pow_succ,show (d-1).succ = d by omega]
  have extra := Nat.two_pow_pos (d-width ws k)
  omega

theorem unit_pair (fits : Fits ws d) (pos : 0 < d) (a : 0 < width ws i)
    (b : 0 < width ws j) (c : 0 < width ws k)
    (diff : i ≠ j) (first : k ≠ i) (last : k ≠ j) :
    3 ≤ width ws i + width ws j := by
  apply Nat.le_of_not_gt
  intro bad
  have empty := exhaust fits pos (show width ws i = 1 by omega)
    (show width ws j = 1 by omega) diff first last
  omega

end RCompress.Deflate.Coupled
