import RCompress.Formats.Brotli.Snapshots.Order.WeightedAccess

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Tail

abbrev Search := Aim → List Nat

namespace Family

structure Good (f : Family) (n : Nat) (g : Search) : Prop where
  perm : ∀ k, (g k).Perm (List.range n)
  sum : ∀ x, x.Perm (List.range n) → (f.point (g .sum)).leftOf (f.point x)
  body : ∀ x, x.Perm (List.range n) → (f.point (g .body)).rightOf (f.point x)
  two : ∀ x, x.Perm (List.range n) → (f.point x).last ≤ 2 →
    (f.point (g .two)).last ≤ 2 ∧ (f.point (g .two)).prior ≤ (f.point x).prior

variable {n : Nat} {f : Family} {g : Search}

def ideal (f : Family) (n : Nat) : Search := fun k => solve n (f.target n k)

theorem best (v : f.Valid n) (small : n ≤ 16) : f.Good n (f.ideal n) := by
  have perm (k : Aim) := (OrderDP.optimum n (f.target n k)).1
  have win (k : Aim) (x : List Nat) (p : x.Perm (List.range n)) :
      objective (f.target n k) x ≤ objective (f.target n k) (f.ideal n k) := by
    obtain ⟨_,eq,ok⟩ := OrderDP.optimum n (f.target n k)
    exact Nat.le_trans (ok x p) (Nat.le_of_eq eq)
  exact ⟨perm,fun x h => (left v small (perm .sum) h).mp (win .sum x h),
    fun x h => (right v small (perm .body) h).mp (win .body x h),
    fun x h => qualifies v small (perm .two) h (win .two x h)⟩

theorem prepared (v : f.Valid n) (room : f.Room) (small : n ≤ 16) (r : Zeta.Rates)
    (hint cap : Nat) : f.Good n (f.prepare r hint cap n).assign := by
  have eq : (f.prepare r hint cap n).assign = f.ideal n :=
    funext fun k => correct r hint cap room small k
  rw [eq]
  exact best v small

theorem allThree (v : f.Valid n) (small : n ≤ 16) (ok : f.Good n g)
    {u : Nat} (size : f.terminal.length ≤ 8*u) (x : List Nat) (p : x.Perm (List.range n)) :
    min (min (f.price u (g .sum)) (f.price u (g .body))) (f.price u (g .two)) ≤
      f.price u x :=
  Point.triple size (bounded v (ok.perm .body) small).1 (ok.sum x p) (ok.body x p)
    (ok.two x p) f.pages

end Family

end Tail

end Pages

end RCompress.Brotli.Snapshots.OrderDP
