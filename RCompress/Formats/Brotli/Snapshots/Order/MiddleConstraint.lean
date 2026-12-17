import RCompress.Formats.Brotli.Snapshots.Order.WeightedReward

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Tail

namespace Family

def prize (f : Family) := 4*f.earlier.length+1

def gate (n x : Nat) : Reward :=
  if 4 < n then one n x 2 else fun _ => 0

def middle (f : Family) (n : Nat) : Reward :=
  fun i => 1*reward n f.earlier i + f.prize*gate n (key f.terminal) i

variable {n : Nat} {f : Family} {a b : List Nat}

theorem earned (v : f.Valid n) (p : a.Perm (List.range n)) :
    objective (gate n (key f.terminal)) a =
      if 4 < n ∧ (f.point a).last ≤ 2 then 1 else 0 := by
  rw [gate]
  split
  next lt =>
    rw [oneEq p v.2 (power.mpr (show 2^2 < n from lt))]
    simp [lt,point]
  next lo => simp [lo,objective,List.map_const',List.sum_replicate_nat]

theorem centerPrice (v : f.Valid n) (p : a.Perm (List.range n)) :
    objective (f.middle n) a + (f.point a).prior =
      f.earlier.length*bits n + if 4 < n ∧ (f.point a).last ≤ 2 then f.prize else 0 := by
  unfold middle
  rw [affine,earned v p,Nat.one_mul]
  have h := priorAccount v p
  split <;> simp only [Nat.mul_zero,Nat.mul_one] <;> omega

theorem qualifies (v : f.Valid n) (small : n ≤ 16)
    (pa : a.Perm (List.range n)) (pb : b.Perm (List.range n))
    (win : objective (f.middle n) b ≤ objective (f.middle n) a) (ok : (f.point b).last ≤ 2) :
    (f.point a).last ≤ 2 ∧ (f.point a).prior ≤ (f.point b).prior := by
  have ha := centerPrice v pa
  have hb := centerPrice v pb
  by_cases hi : 4 < n
  · rw [ite_eq_left ⟨hi,ok⟩] at hb
    split at ha
    next h => exact ⟨h.2,by omega⟩
    next =>
      have limit := (bounded v pb small).2
      unfold prize at hb
      omega
  · have le := Nat.le_trans (high v pa) ((Snapshots.width n 2).mpr (by omega))
    simp only [hi,false_and,↓reduceIte] at ha hb
    exact ⟨le,by omega⟩

end Family

end Tail

end Pages

end RCompress.Brotli.Snapshots.OrderDP
