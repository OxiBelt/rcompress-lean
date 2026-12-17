import RCompress.Formats.Brotli.Snapshots.Order.PageFamily

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Tail

theorem scale {α : Type} (xs : List α) (f : α → Nat) (k : Nat) :
    (xs.map (fun x => k*f x)).sum = k*(xs.map f).sum := by
  induction xs with
  | nil => simp
  | cons x xs ih => rw [List.map_cons,List.sum_cons,List.map_cons,List.sum_cons,ih,Nat.mul_add]

theorem affine (u v : Reward) (order : List Nat) (p q : Nat) :
    objective (fun i => p*u i+q*v i) order =
      p*objective u order+q*objective v order := by
  rw [objective,sum_add,scale,scale]
  rfl

namespace Family

def extreme (f : Family) (n k : Nat) : Reward :=
  fun i => 5*reward n f.earlier i+k*utility n (key f.terminal) i

variable {n : Nat} {f : Family} {a b : List Nat}

theorem budget (v : f.Valid n) (p : a.Perm (List.range n)) (k : Nat) :
    objective (f.extreme n k) a + (5*(f.point a).prior + k*(f.point a).last) =
      5*(f.earlier.length*bits n)+k*bits n := by
  unfold extreme
  rw [affine,←priorAccount v p]
  have h := congrArg (k * ·) (lastAccount v p)
  rw [Nat.mul_add] at h
  omega

theorem left (v : f.Valid n) (small : n ≤ 16)
    (pa : a.Perm (List.range n)) (pb : b.Perm (List.range n)) :
    objective (f.extreme n 4) b ≤ objective (f.extreme n 4) a ↔ (f.point a).leftOf (f.point b) := by
  rw [←Point.first (bounded v pa small).1 (bounded v pb small).1]
  have ha := budget v pa 4
  have hb := budget v pb 4
  unfold Point.leftCost
  omega

theorem right (v : f.Valid n) (small : n ≤ 16)
    (pa : a.Perm (List.range n)) (pb : b.Perm (List.range n)) :
    objective (f.extreme n 1) b ≤ objective (f.extreme n 1) a ↔ (f.point a).rightOf (f.point b) := by
  rw [←Point.second (bounded v pa small).1 (bounded v pb small).1]
  have ha := budget v pa 1
  have hb := budget v pb 1
  unfold Point.rightCost
  omega

end Family

end Tail

end Pages

end RCompress.Brotli.Snapshots.OrderDP
