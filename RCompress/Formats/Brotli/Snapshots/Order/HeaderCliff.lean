import RCompress.Formats.Brotli.Snapshots.Order.ShortFrontier

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Tail

namespace Point

def directory (pages s : Nat) := (Narrow.space s * pages + 7)/8

theorem directory_mono (p : Nat) {x y : Nat} (le : x ≤ y) :
    directory p x ≤ directory p y := by
  have h := Nat.mul_le_mul_right p (monotone le)
  unfold directory
  omega

theorem delta (p s : Nat) :
    directory p (s+1) ≤ directory p s + (p+7)/8 := by
  have h := Narrow.space_iff.mp (Nat.le_refl (Narrow.space s))
  have le : Narrow.space (s+1) ≤ Narrow.space s+1 := by
    rw [Narrow.space_iff,Nat.pow_succ];omega
  have bound := Nat.mul_le_mul_right p le
  rw [Nat.succ_mul] at bound
  unfold directory
  omega

theorem edge (p s : Nat) (h : directory p s < directory p (s+1)) :
    s+1 = 2^Narrow.space s := by
  have lt := Narrow.space_iff.mp (Nat.le_refl (Narrow.space s))
  by_cases top : s+1 < 2^Narrow.space s
  · have bound := Nat.mul_le_mul_right p (Narrow.space_iff.mpr top)
    unfold directory at h
    omega
  · omega

variable {l r : Point} {u t pages : Nat}

theorem rise (h : l.refineGap r u t pages) :
    directory pages (r.prior+3)+2 ≤ directory pages (r.prior+4) := by
  obtain ⟨⟨hl,hr,hp⟩,win⟩ := h
  have a := Nat.lt_of_lt_of_le win (Nat.min_le_left ..)
  have b := Nat.lt_of_lt_of_le win (Nat.min_le_right ..)
  have low := directory_mono pages (show r.prior+2 ≤ r.prior+3 by omega)
  simp only [bytes,payload,missing,total,hl,hr,hp,Nat.add_zero,Nat.zero_mul,
    Nat.add_assoc,Nat.mul_add,Nat.mul_one,show 1+2=(3:Nat) by decide] at a b
  unfold directory at low ⊢
  omega

theorem restriction (h : l.refineGap r u t pages) :
    8 < pages ∧ r.total = 2^Narrow.space (r.prior+3) := by
  have up := rise h
  change directory pages (r.prior+3)+2 ≤ directory pages (r.prior+3+1) at up
  have le := delta pages (r.prior+3)
  have eq := edge pages (r.prior+3) (by omega)
  rw [total,h.1.2.1]
  exact ⟨by omega,eq⟩

end Point

end Tail

end Pages

end RCompress.Brotli.Snapshots.OrderDP
