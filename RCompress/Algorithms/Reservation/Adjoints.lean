import RCompress.Algorithms.Reservation.LastOfLevel

namespace RCompress.LZ.Reservation

namespace Regret

namespace Levels

namespace Trade

def up (s : Shape) : Nat → Nat → Nat
  | 0,x => x
  | k+1,x => s.high (up s k x)

def down (s : Shape) : Nat → Nat → Nat
  | 0,x => x
  | k+1,x => down s k (s.parent x)

theorem inverse (s : Shape) (k x y : Nat) : down s k x ≤ y ↔ x ≤ up s k y := by
  induction k generalizing x with
  | zero => rfl
  | succ k ih => rw [down,up,ih,s.adjoint]

theorem restore (s : Shape) (k x : Nat) : down s k (up s k x) = x := by
  induction k with
  | zero => rfl
  | succ k ih => rw [up,down,upperParent,ih]

theorem start (s : Shape) (k x : Nat) : up s (k+1) x = up s k (s.high x) := by
  induction k with
  | zero => rfl
  | succ k ih => rw [up,ih];rfl

theorem monotoneUp (s : Shape) (k : Nat) {x y : Nat} (le : x ≤ y) : up s k x ≤ up s k y :=
  (inverse s k _ _).mp (by rwa [restore])

theorem edgeEq (s : Shape) (k : Nat) : up s k 0 = edge s k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [edge,up,ih]

theorem levels (s : Shape) (k v : Nat) : depth s (down s k v) = depth s v-k := by
  induction k generalizing v with
  | zero => rfl
  | succ k ih =>
    rw [down,ih]
    rcases Nat.eq_zero_or_pos v with z|live
    · subst v;rw [Levels.origin,depthZero];omega
    · rw [depthStep s live];omega

end Trade

end Levels

end Regret

end RCompress.LZ.Reservation
