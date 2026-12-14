import RCompress.Core.PhaseTerminal

namespace RCompress.Wire.PhaseMap

/-- Each pair is independent. An odd last entry is carried unchanged. -/
def pair : List Effect → List Effect
  | [] => []
  | [x] => [x]
  | a::b::tail => thenDo a b :: pair tail

theorem pair_fold (xs : List Effect) : fold (pair xs) = fold xs := by
  induction xs using pair.induct with
  | case1 | case2 => rfl
  | case3 a b tail ih => simp only [pair,fold,ih,assoc]

theorem size (xs : List Effect) : (pair xs).length = (xs.length+1)/2 := by
  induction xs using pair.induct with
  | case1 | case2 => simp [pair]
  | case3 a b tail ih => simp only [pair,List.length_cons,ih];omega

def levels : Nat → List Effect → List Effect
  | 0,xs => xs
  | n+1,xs => levels n (pair xs)

def work : Nat → Nat → Nat
  | 0,_ => 0
  | n+1,k => k/2 + work n ((k+1)/2)

theorem equivalent (t : Nat) (xs : List Effect) : fold (levels t xs) = fold xs := by
  induction t generalizing xs with
  | zero => rfl
  | succ t ih => rw [levels,ih,pair_fold]

theorem width (t : Nat) (xs : List Effect) (k : Nat) :
    (levels t xs).length ≤ k ↔ xs.length ≤ k*2^t := by
  induction t generalizing xs with
  | zero => simp [levels]
  | succ t ih => rw [levels,ih,size,Nat.pow_succ,← Nat.mul_assoc];omega

theorem cost (t : Nat) (xs : List Effect) :
    work t xs.length + (levels t xs).length = xs.length := by
  induction t generalizing xs with
  | zero => simp [levels,work]
  | succ t ih =>
    rw [work,levels,← size,Nat.add_assoc,ih,size]
    omega

def depth (n : Nat) := if n ≤ 1 then 0 else (n-1).log2 + 1

theorem depth_iff {n t : Nat} : depth n ≤ t ↔ n ≤ 2^t := by
  rw [depth]
  split
  · have := Nat.two_pow_pos t;omega
  next large =>
    have spec := Nat.log2_lt (n := n-1) (k := t) (by omega)
    omega

theorem last_level (xs : List Effect) :
    (levels (depth xs.length) xs).length ≤ 1 ∧
      work (depth xs.length) xs.length = xs.length-1 := by
  have le := (width (depth xs.length) xs 1).mpr (by
    rw [Nat.one_mul];exact depth_iff.mp (Nat.le_refl _))
  have zero := width (depth xs.length) xs 0
  rw [Nat.zero_mul] at zero
  have charge := cost (depth xs.length) xs
  exact ⟨le,by omega⟩

def parallel (xs : List Effect) :=
  (levels (depth xs.length) xs).headD (.linear 0)

theorem parallel_eq (xs : List Effect) : parallel xs = fold xs := by
  have one := (last_level xs).1
  unfold parallel
  rw [← equivalent (depth xs.length) xs]
  cases eq : levels (depth xs.length) xs with
  | nil => rfl
  | cons x tail =>
    rw [eq,List.length_cons] at one
    have h := List.length_eq_zero_iff.mp (show tail.length = 0 by omega)
    subst tail
    apply unique
    intro p _
    simp only [List.headD_cons,fold,compose]
    rfl

/-- Ordered binary schedules must combine all input fragments. -/
inductive Pipeline where
  | item (x : Effect)
  | join (left right : Pipeline)

def Pipeline.count : Pipeline → Nat
  | .item _ => 1
  | .join l r => l.count + r.count

def Pipeline.steps : Pipeline → Nat
  | .item _ => 0
  | .join l r => max l.steps r.steps + 1

theorem least (t : Pipeline) : depth t.count ≤ t.steps := by
  rw [depth_iff]
  induction t with
  | item => exact Nat.le_refl _
  | join l r hl hr =>
    rw [Pipeline.count,Pipeline.steps,Nat.pow_succ,Nat.mul_two]
    exact Nat.add_le_add
      (Nat.le_trans hl (Nat.pow_le_pow_right (by decide) (Nat.le_max_left ..)))
      (Nat.le_trans hr (Nat.pow_le_pow_right (by decide) (Nat.le_max_right ..)))

end RCompress.Wire.PhaseMap
