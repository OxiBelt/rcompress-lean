import RCompress.Formats.Brotli.DistancePlan

namespace RCompress.Brotli.Encode

variable {p : Distances} {r : Recent} {d : Nat} {i : Index}

theorem group_parts (row extra : Nat) (small : extra < 2^(row/2+1)) :
    let w := row/2+1
    let h := (2+row%2)*2^w+extra
    4 ≤ (2+row%2)*2^w ∧ h.log2-1 = w ∧
    2*(w-1)+(h/2^w-2) = row ∧ h%2^w = extra := by
  let w := row/2+1
  let h := (2+row%2)*2^w+extra
  change extra < 2^w at small
  have large := Nat.pow_le_pow_right (by decide : 0 < 2)
    (show 1 ≤ w by unfold w;omega)
  have minimum := Nat.mul_le_mul_right (2^w) (show 2 ≤ 2+row%2 by omega)
  have maximum := Nat.mul_le_mul_right (2^w) (show 2+row%2 ≤ 3 by omega)
  have depth := (Nat.log2_eq_iff (n := h) (k := w+1) (by unfold h;omega)).mpr
    (by unfold h;rw [Nat.pow_succ 2 (w+1),Nat.pow_succ 2 w];omega)
  have q : h/2^w = 2+row%2 := by
    rw [show h = extra+2^w*(2+row%2) by unfold h;rw [Nat.mul_comm,Nat.add_comm],
      Nat.add_mul_div_left _ _ (Nat.two_pow_pos _),Nat.div_eq_of_lt small,Nat.zero_add]
  have digit : h%2^w = extra := by
    rw [show h = extra+2^w*(2+row%2) by unfold h;rw [Nat.mul_comm,Nat.add_comm],
      Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt small]
  exact ⟨by change 4 ≤ (2+row%2)*2^w;omega,by rw [depth];rfl,
    by change 2*(w-1)+(h/2^w-2) = row;rw [q];unfold w;omega,digit⟩

theorem undo (p : Distances) (i : Index) (group : p.afterDirect ≤ i.code)
    (fit : i.extra < 2^p.bits i.code) :
    numeric p (p.fromExtra i.code i.extra) = i := by
  let y := p.row i.code
  let w := y/2+1
  let h := (2+y%2)*2^w+i.extra
  let lo := (i.code-p.afterDirect)%p.scale
  let d := p.fromExtra i.code i.extra
  have power : p.bits i.code = w := ite_eq_right (Nat.not_lt_of_ge group)
  rw [power] at fit
  obtain ⟨cap,depth,row,digit⟩ := group_parts y i.extra fit
  change 4 ≤ (2+y%2)*2^w at cap
  change h.log2-1 = w at depth
  change 2*(w-1)+(h/2^w-2) = y at row
  change h%2^w = i.extra at digit
  have amount : d-p.direct-1 = lo+p.scale*(h-4) := by
    unfold d h lo
    rw [Distances.fromExtra,power,Nat.mul_comm p.scale,
      show (2+y%2)*2^w+i.extra-4 = (2+y%2)*2^w-4+i.extra by omega]
    change ((2+y%2)*2^w-4+i.extra)*p.scale + _ + p.direct + 1 - _ - _ = _
    omega
  have positive : 0 < p.scale := Nat.two_pow_pos _
  have low : lo < p.scale := Nat.mod_lt _ positive
  have exact : (d-p.direct-1)/p.scale+4 = h := by
    rw [amount,Nat.add_mul_div_left _ _ positive,Nat.div_eq_of_lt low,Nat.zero_add]
    unfold h;omega
  have sign : (d-p.direct-1)%p.scale = lo := by
    rw [amount,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt low]
  have more : ¬d ≤ p.direct := by unfold d;rw [Distances.fromExtra];omega
  change numeric p d = _
  simp only [numeric,Distances.inverse,more,↓reduceIte,exact,sign,depth,row,digit]
  have spread : lo+p.scale*y = i.code-p.afterDirect := Nat.mod_add_div ..
  rw [spread,Nat.add_sub_of_le group]

/-- The numeric representation is unique even when a recent-distance
    alias may spell the same value with a code below sixteen. -/
theorem Index.unique (ok : i.Valid p r d) (tag : 16 ≤ i.code) : numeric p d = i := by
  obtain ⟨_,small,eq,_⟩ := ok
  rw [Distances.resolve,ite_eq_right (Nat.not_lt_of_ge tag)] at eq
  split at eq
  next direct =>
    have short : p.bits i.code = 0 := ite_eq_left direct
    rw [short] at small
    have low : d ≤ p.direct := by unfold Distances.afterDirect at direct;omega
    rw [numeric,Distances.inverse,ite_eq_left low];dsimp only
    rw [show 15+d = i.code by omega,← show i.extra = 0 by omega]
  next far =>
    rw [← eq];exact undo p i (Nat.le_of_not_gt far) small

end RCompress.Brotli.Encode
