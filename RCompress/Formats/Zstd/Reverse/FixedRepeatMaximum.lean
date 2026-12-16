import RCompress.Formats.Zstd.Reverse.FixedRepeatCover

namespace RCompress.Zstd.Backward.Fixed

def menu (n : Nat) (r : Repeats) :=
  (candidates n r).filter (fun x => decide (Kinded x.1 x.2))

def count (n : Nat) (r : Repeats) :=
  8 + (if r.first = r.second then 2 else 4) +
      (if r.second = r.third then 2 else 4) +
      (if n = 0 ∧ r.first ≤ 1 then 0 else 4)

theorem distinct (n : Nat) (r : Repeats) : (menu n r).Nodup := by
  apply List.Pairwise.filter
  unfold candidates
  split <;> try split
  all_goals simp [product,free,fixed]

theorem exact {x : Cube} {k : Link} {r : Repeats} {n : Nat} :
    (x,k) ∈ menu n r ↔ Kinded x k ∧ (expand (some (x,k))).Holds n r := by
  rw [menu,List.mem_filter,decide_eq_true_eq]
  refine ⟨?_,fun h => ⟨included h.1 h.2,h.1⟩⟩
  rintro ⟨hit,allowed⟩
  refine ⟨allowed,?_⟩
  obtain ⟨a,b,c⟩ := x
  rw [candidates] at hit
  by_cases empty : n = 0
  · subst n
    by_cases high : 1 < r.first
    · cases k <;> simp [row,high,free,fixed] at hit <;>
        simp [expand,derive,Boundary.Holds,Boundary.field,accepts,Cube.Holds,fits] <;> grind
    · cases k <;> simp [row,high,free,fixed] at hit <;>
        simp [expand,derive,Boundary.Holds,Boundary.field,accepts,Cube.Holds,fits] <;> grind
  · cases k <;> simp [row,empty,free,fixed] at hit <;>
      simp [expand,Boundary.Holds,Boundary.field,empty,accepts,Cube.Holds,fits] <;> grind

def take (x : Cube × Link) := decide (Kinded x.1 x.2)

theorem unbound (a b c : Nat) :
    ((product .same (free a) (free b) (free c)).filter take).length = 8 := by
  simp [product,free,take,Kinded]

theorem first (a b c : Nat) :
    ((product .firstPair (fixed a) (free b) (free c)).filter take).length =
      if a = b then 2 else 4 := by
  by_cases eq : a = b <;> simp [product,free,fixed,take,Kinded,eq]

theorem last (a b c : Nat) :
    ((product .lastPair (free a) (fixed b) (free c)).filter take).length =
      if b = c then 2 else 4 := by
  by_cases eq : b = c <;> simp [product,free,fixed,take,Kinded,eq]

theorem minus (a b c : Nat) :
    ((product .minus (free a) (free b) (fixed c)).filter take).length = 4 := by
  simp [product,free,fixed,take,Kinded]

theorem amount (n : Nat) (r : Repeats) : (menu n r).length = count n r := by
  change ((candidates n r).filter take).length = _
  by_cases lit : n = 0 <;> by_cases hi : 1 < r.first <;>
    simp [count,candidates,lit,hi,show r.first ≤ 1 ↔ ¬1 < r.first by omega,
      List.filter_append,first,last,unbound,minus,eq_comm,Nat.add_assoc]

theorem span (n : Nat) (r : Repeats) :
    12 ≤ (menu n r).length ∧ (menu n r).length ≤ 20 := by
  rw [amount,count]
  repeat' split
  all_goals omega

theorem sharp :
    (menu 0 ⟨1,1,1⟩).length = 12 ∧ (menu 0 initial).length = 16 ∧
    (menu 1 initial).length = 20 := by
  simp only [amount]
  decide +kernel

end RCompress.Zstd.Backward.Fixed
