import RCompress.Algorithms.GainBuckets

namespace RCompress.Marginal

structure Cut where
  fee : Nat
  ties : Nat
  deriving DecidableEq, BEq, Repr

def Bins.cut (s : Bins) (k : Nat) : Cut :=
  let a := s.nine
  let b := a+s.eight
  let c := b+s.seven
  let d := c+s.four
  let e := d+s.two
  if k ≤ a then ⟨9,k⟩
  else if k ≤ b then ⟨8,k-a⟩
  else if k ≤ c then ⟨7,k-b⟩
  else if k ≤ d then ⟨4,k-c⟩
  else if k ≤ e then ⟨2,k-d⟩
  else if k ≤ e+s.one then ⟨1,k-e⟩
  else ⟨0,k-(e+s.one)⟩

def solve (xs : List Nat) (k : Nat) :=
  let c := (train xs).cut k
  mark c.fee c.ties xs

def optimum (xs : List Nat) (k : Nat) := (select xs (solve xs k)).sum

variable {xs : List Nat} {k : Nat}

theorem threshold (ok : Domain xs) (k : Nat) :
    let c := (train xs).cut k
    Valid c.fee k xs ∧ c.ties = k-above c.fee xs ∧ (0 < c.fee ↔ k ≤ above 0 xs) := by
  have eq := census ok
  rw [train_eq ok]
  simp only [Bins.cut]
  repeat' split
  all_goals simp only [Valid,totals,Bins.size] at * <;> omega

theorem optimal (ok : Domain xs) (k : Nat) :
    let c := (train xs).cut k
    let ys := select xs (solve xs k)
    ys.Sublist xs ∧ ys.length = min k (above 0 xs) ∧
    ys.sum = dual c.fee k xs ∧ ∀ a, Attains xs k a → a ≤ ys.sum := by
  obtain ⟨valid,ties,positive⟩ := threshold ok k
  obtain ⟨sub,small,full,eq,opt⟩ := solved valid
  simp only [solve,ties]
  refine ⟨sub,?_,eq,opt⟩
  by_cases room : k ≤ above 0 xs
  · rw [Nat.min_eq_left room];exact full (positive.mpr room)
  · have zero := Nat.eq_zero_of_not_pos (mt positive.mp room)
    rw [Nat.min_eq_right (by omega : above 0 xs ≤ k),zero]
    exact (count 0 _ xs).trans (by simp)

theorem attainable (ok : Domain xs) (k : Nat) : Attains xs k (optimum xs k) := by
  obtain ⟨sub,size,_⟩ := optimal ok k
  exact ⟨_,sub,by rw [size];omega,rfl⟩

theorem minimum (ok : Domain xs) (k : Nat) :
    optimum xs k = dual ((train xs).cut k).fee k xs ∧
    ∀ t : Nat, optimum xs k ≤ dual t k xs :=
  ⟨(optimal ok k).2.2.1,upper (attainable ok k)⟩

theorem strict (ok : Domain xs) {a b : Nat} (inc : a < b) (room : b ≤ above 0 xs) :
    optimum xs a < optimum xs b := by
  have pos := (threshold ok b).2.2.mpr room
  have le := (minimum ok a).2 ((train xs).cut b).fee
  rw [(minimum ok b).1]
  exact Nat.lt_of_le_of_lt le (Nat.add_lt_add_right (Nat.mul_lt_mul_of_pos_left inc pos) _)

theorem saturated (ok : Domain xs) {k : Nat} (full : above 0 xs < k) :
    optimum xs k = xs.sum := by
  have zero := Nat.eq_zero_of_not_pos (mt (threshold ok k).2.2.mp (Nat.not_le.mpr full))
  rw [(minimum ok k).1,zero]
  simp [dual,surplus]

end RCompress.Marginal
