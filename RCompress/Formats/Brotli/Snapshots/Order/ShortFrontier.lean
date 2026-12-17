import RCompress.Formats.Brotli.Snapshots.Order.InteriorPoint

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Tail

namespace Point

def another (a : Point) (u t high : Nat) :=
  t < 8*u ∧ 0 < a.prior ∧ a.last+2 ≤ high

def refineGap (l r : Point) (u t pages : Nat) :=
  l.gap r ∧ r.missing.bytes u t pages < min (l.bytes u t pages) (r.bytes u t pages)

instance (a : Point) (u t high : Nat) : Decidable (a.another u t high) := by
  unfold another;infer_instance

instance (l r : Point) (u t pages : Nat) : Decidable (l.refineGap r u t pages) := by
  unfold refineGap;infer_instance

variable {u t high pages : Nat} {l r x c : Point}

theorem skip (size : t ≤ 8*u) (a : l.leftOf x) (small : x.last ≤ high)
    (stop : ¬ l.another u t high) (pages : Nat) :
    l.bytes u t pages ≤ x.bytes u t pages := by
  rcases Nat.eq_or_lt_of_le size with rfl|partialSize
  · rw [full,full]
    have h := Nat.mul_le_mul_right pages (monotone a.1)
    have j := Nat.mul_le_mul_left u a.1
    omega
  by_cases good : l.covers x
  · exact mono good size pages
  have h := outsideLeft a good
  exact False.elim (stop ⟨partialSize,by omega,by omega⟩)

theorem pair (size : t ≤ 8*u) (limit : r.last ≤ 4) (a : l.leftOf x) (b : r.rightOf x)
    (stop : ¬ l.refineGap r u t pages) :
    min (l.bytes u t pages) (r.bytes u t pages) ≤ x.bytes u t pages := by
  rcases envelope limit a b with low|high|⟨g,rfl⟩
  · exact Nat.le_trans (Nat.min_le_left ..) (mono low size pages)
  · exact Nat.le_trans (Nat.min_le_right ..) (mono high size pages)
  · exact Nat.le_of_not_gt (fun lt => stop ⟨g,lt⟩)

theorem triple (size : t ≤ 8*u) (limit : r.last ≤ 4) (a : l.leftOf x) (b : r.rightOf x)
    (center : x.last ≤ 2 → c.last ≤ 2 ∧ c.prior ≤ x.prior) (pages : Nat) :
    min (min (l.bytes u t pages) (r.bytes u t pages)) (c.bytes u t pages) ≤
      x.bytes u t pages := by
  rcases envelope limit a b with low|high|⟨_,eq⟩
  · exact Nat.le_trans (Nat.min_le_left ..) (Nat.le_trans (Nat.min_le_left ..) (mono low size pages))
  · exact Nat.le_trans (Nat.min_le_left ..) (Nat.le_trans (Nat.min_le_right ..) (mono high size pages))
  · have w : x.last = 2 := by rw [eq];rfl
    obtain ⟨width,prior⟩ := center (by omega)
    have dom : c.covers x := ⟨prior,by unfold total;omega⟩
    exact Nat.le_trans (Nat.min_le_right ..) (mono dom size pages)

end Point

end Tail

end Pages

end RCompress.Brotli.Snapshots.OrderDP
