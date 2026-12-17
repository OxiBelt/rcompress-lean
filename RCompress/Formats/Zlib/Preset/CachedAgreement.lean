import RCompress.Formats.Zlib.Preset.CompactHistory

namespace RCompress.Zlib.Preset
open Wire LZ

namespace Signature

def cap (t : Nat) := cutoff ⟨min t 10,by omega⟩

theorem clip (x y : Bytes) {w n : Nat} (bound : w ≤ n) :
    common w x y = min w (common n x y) := by
  have le := commonBound w x y
  apply Nat.le_antisymm
  · apply Nat.le_min.mpr
    exact ⟨le,(Preset.prefixEq (Nat.le_trans le bound) x y).mpr
      ((Preset.prefixEq le x y).mp (Nat.le_refl _))⟩
  · have lw : min w (common n x y) ≤ w := Nat.min_le_left ..
    exact (Preset.prefixEq lw x y).mpr
      ((Preset.prefixEq (Nat.le_trans lw bound) x y).mp (Nat.min_le_right ..))

theorem distribute (x y : Nat) : tier (min x y) = min (tier x) (tier y) := by
  rcases Nat.le_total x y with a|b
  · rw [Nat.min_eq_left a,Nat.min_eq_left (show tier x ≤ tier y from mono _ a)]
  · rw [Nat.min_eq_right b,Nat.min_eq_right (show tier y ≤ tier x from mono _ b)]

theorem capped {t : Nat} (small : t < 11) :
    cap t ≤ 32768 ∧ t ≤ tier (cap t) := by
  have spec := table ⟨min t 10,by omega⟩
  refine ⟨spec.1,?_⟩
  by_cases pos : 0 < t
  · have ok : 0 < (⟨min t 10,by omega⟩ : Fin 11).val := by dsimp;omega
    rw [cap,spec.2 ok]
    dsimp;omega
  · omega

def limitPair (t : Nat) (a b : Image) :=
  if a.identifier = b.identifier then min t (tier (common (cap t) a.recent b.recent)) else 0

theorem enough {t : Nat} (small : t < 11) (a b : Image) :
    limitPair t a b = min t (pair a b) := by
  rw [limitPair,pair]
  split
  · have h := capped small
    rw [clip _ _ h.1,distribute,←Nat.min_assoc,Nat.min_eq_left h.2]
  · simp

theorem equivalent {t : Nat} (small : t < 11) (d e : Bytes) :
    limitPair t (freeze d) (freeze e) = min t (tag d e) := by rw [enough small,paired]

end Signature

end RCompress.Zlib.Preset
