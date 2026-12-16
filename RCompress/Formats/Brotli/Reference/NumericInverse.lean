import RCompress.Formats.Brotli.Reference.ExtraSpan

namespace RCompress.Brotli.Singleton
open Wire Encode

/-- A bit budget also bounds the entire inverse symbol position,
    which matters when the large alphabet has inactive suffixes. -/
theorem affordable {p : Distances} {d k : Nat} (bound : d ≤ reach p k) :
    (numeric p d).code < p.afterDirect+2*k*p.scale ∧ p.bits (numeric p d).code ≤ k := by
  have stride : 0 < p.scale := Nat.two_pow_pos _
  have lo : 4 ≤ 2^(k+2) := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : 2 ≤ k+2)
  by_cases near : d ≤ p.direct
  · have fit : (numeric p d).code < p.afterDirect := by
      simp only [numeric,Distances.inverse,ite_eq_left near,Distances.afterDirect]
      omega
    rw [Distances.bits,ite_eq_left fit];omega
  let x := d-p.direct-1
  let h := x / p.scale + 4
  let w := h.log2 - 1
  let group := 2*(w-1)+(h/2^w-2)
  have hi : h < 2^(k+2) := by
    have t : x / p.scale < 2^(k+2)-4 := by
      rw [Nat.div_lt_iff_lt_mul stride]
      unfold reach at bound
      unfold x;omega
    unfold h;omega
  have wide : 4 ≤ h := Nat.le_add_left ..
  obtain ⟨a,b,c⟩ := Distances.high_bounds wide
  have kl := (Nat.log2_lt (by omega : h ≠ 0)).mpr hi
  have fee : w ≤ k := by unfold w;omega
  have few : group < 2*k := by unfold group w;omega
  have symbol : (numeric p d).code = p.afterDirect+(x%p.scale+p.scale*group) := by
    simp only [numeric,Distances.inverse,ite_eq_right near]
    rfl
  have cap := Nat.mul_le_mul_left p.scale few
  rw [Nat.mul_succ,Nat.mul_comm p.scale (2*k)] at cap
  have low := Nat.mod_lt x stride
  have upper : (numeric p d).code < p.afterDirect+2*k*p.scale := by omega
  have pos : p.afterDirect ≤ (numeric p d).code := by omega
  have row : p.row (numeric p d).code = group := by
    rw [Distances.row,symbol,Nat.add_sub_cancel_left,Nat.add_mul_div_left _ _ stride,
      Nat.div_eq_of_lt low,Nat.zero_add]
  rw [Distances.bits,ite_eq_right (Nat.not_lt_of_le pos),row]
  exact ⟨upper,by omega⟩

theorem eligible {large : Bool} {c : ConfigId} {d k : Nat} (lo : 0 < d)
    (limit : d ≤ reach (params large c) k)
    (allowed : (params large c).afterDirect+2*k*(params large c).scale ≤
      (params large c).cutoff 63) :
    legal large c (numeric (params large c) d) d ∧
      fee large c (numeric (params large c) d) ≤ field large c+k := by
  obtain ⟨slot,low⟩ := affordable limit
  have fit := (Distances.allowed_cut (limits large c).1).mpr (Nat.lt_of_lt_of_le slot allowed)
  obtain ⟨_,fits,back⟩ := (params large c).inverse_extra {} lo
  exact ⟨⟨fit,fits,back,lo⟩,Nat.add_le_add_left low _⟩

end RCompress.Brotli.Singleton
