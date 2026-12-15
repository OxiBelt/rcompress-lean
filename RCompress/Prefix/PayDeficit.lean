import RCompress.Spec.SingleLength

namespace RCompress.PrefixCode.Bid.Repair
open Dual

def depth (b h d : Nat) := b-(slots b d-h).log2

def offer (b h f d : Nat) : Option Move :=
  if 0 < h ∧ h < slots b d then
    let e := depth b h d
    some ⟨0,e,f*(e-d)⟩
  else none

variable {b h f d e : Nat} {fs ls : List Nat} {m : Move}

theorem apply_depth (pos : 0 < h) (room : h < slots b d) :
    d < depth b h d ∧ depth b h d ≤ b ∧ slots b (depth b h d) + h ≤ slots b d := by
  have nz : slots b d - h ≠ 0 := by omega
  have upper : (slots b d - h).log2 < b-d :=
    (Nat.log2_lt nz).mpr (show slots b d - h < slots b d by omega)
  have low := Nat.log2_self_le nz
  have eq : slots b (depth b h d) = 2^(slots b d-h).log2 := by
    rw [slots,depth,Nat.sub_sub_self (by omega)]
  rw [eq];unfold depth;omega

theorem minimal (enough : slots b e+h ≤ slots b d) : depth b h d ≤ e := by
  have positive : 0 < slots b e := Nat.two_pow_pos _
  have nz : slots b d-h ≠ 0 := by omega
  have le : b-e ≤ (slots b d-h).log2 :=
    (Nat.le_log2 nz).mpr (show slots b e ≤ slots b d - h by omega)
  unfold depth;omega

theorem available (hit : offer b h f d = some m) : Single b h (f::fs) (d::ls) m := by
  rw [offer] at hit
  split at hit
  next valid =>
    cases hit
    have result := apply_depth valid.1 valid.2
    exact .now result.1 result.2.1 result.2.2
  next => contradiction

theorem offer_le (debt : 0 < h) (enough : slots b e+h ≤ slots b d) (f : Nat) :
    ∃ m, offer b h f d = some m ∧ m.fee ≤ f*(e-d) := by
  have positive : 0 < slots b e := Nat.two_pow_pos _
  rw [offer,ite_eq_left (And.intro debt (show h < slots b d by omega))]
  exact ⟨_,rfl,Nat.mul_le_mul_left f (Nat.sub_le_sub_right (minimal enough) d)⟩

end RCompress.PrefixCode.Bid.Repair
