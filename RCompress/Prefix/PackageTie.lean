import RCompress.Prefix.Saturation
import RCompress.Prefix.Kraft

namespace RCompress.PrefixCode.PM

def scale (n b : Nat) := n*b + 1

def adjusted (b : Nat) (xs : Prices) := xs.map fun x => scale xs.length b * x + 1

def complete (xs : Prices) (b : Nat) := encode (adjusted b xs) b

@[simp] theorem adjusted_size (b : Nat) (xs : Prices) : (adjusted b xs).length = xs.length := by
  simp [adjusted]

theorem adjusted_sorted {xs : Prices} (ok : Sorted xs) (b : Nat) : Sorted (adjusted b xs) := by
  rw [Sorted,adjusted,List.pairwise_map]
  exact List.Pairwise.imp (fun h => Nat.add_le_add_right (Nat.mul_le_mul_left _ h) _) ok

theorem adjusted_positive (b : Nat) (xs : Prices) : ∀ x ∈ adjusted b xs, 0 < x := by
  intro x mem
  obtain ⟨_,_,rfl⟩ := List.mem_map.mp mem
  exact Nat.zero_lt_succ _

variable {b : Nat} {xs ls : List Nat}

theorem complete_ok (sorted : Sorted xs) (depth : 0 < b) (room : xs.length ≤ 2^b) :
    Kraft xs.length b (complete xs b) := by
  simpa [complete] using encode_ok (adjusted_sorted sorted b) depth (by simpa)

theorem complete_area (sorted : Sorted xs) (depth : 0 < b) (many : 2 ≤ xs.length)
    (room : xs.length ≤ 2^b) : area b (complete xs b) = 2^b :=
  full (adjusted_sorted sorted b) depth (by simpa) (by simpa) (adjusted_positive b xs)

theorem expand_cost (k : Nat) (size : ls.length = xs.length) :
    pathCost (xs.map (fun x => k*x+1)) ls = k*pathCost xs ls + ls.sum := by
  induction xs generalizing ls with
  | nil => simp [List.length_eq_zero_iff.mp size,pathCost]
  | cons x xs ih =>
    cases ls with
    | nil => contradiction
    | cons v vs =>
      rw [List.map_cons,path_cons,path_cons,ih (Nat.succ.inj size),List.sum_cons,Nat.add_mul,
        Nat.one_mul,Nat.mul_add,Nat.mul_assoc]
      omega

theorem adjustment (b : Nat) (size : ls.length = xs.length) :
    pathCost (adjusted b xs) ls = scale xs.length b * pathCost xs ls + ls.sum :=
  expand_cost _ size

theorem sum_limit (ok : Kraft xs.length b ls) : ls.sum < scale xs.length b := by
  have bound (widths : List Nat) (fit : ∀ k ∈ widths, k ≤ b) :
      widths.sum ≤ widths.length*b := by
    induction widths with
    | nil => simp
    | cons k ks ih =>
      obtain ⟨head,tail⟩ := List.forall_mem_cons.mp fit
      have := ih tail
      rw [List.sum_cons,List.length_cons,Nat.succ_mul]
      omega
  have le := bound ls ok.depth
  rw [ok.size] at le
  exact Nat.lt_succ_of_le le

/-- Lexicographic optimality. First minimize the given weighted path
    length. Among ties minimize the sum of all lengths. -/
theorem complete_min (sorted : Sorted xs) (depth : 0 < b) (room : xs.length ≤ 2^b)
    (other : Kraft xs.length b ls) :
    let picked := complete xs b
    pathCost xs picked ≤ pathCost xs ls ∧
      (pathCost xs picked = pathCost xs ls → picked.sum ≤ ls.sum) := by
  have valid := complete_ok sorted depth room
  have best : pathCost (adjusted b xs) (complete xs b) ≤ pathCost (adjusted b xs) ls :=
    minimum (adjusted_sorted sorted b) depth (by simpa)
  rw [adjustment _ valid.size,adjustment _ other.size] at best
  constructor
  · apply Nat.le_of_not_gt
    intro better
    have le := Nat.mul_le_mul_left (scale xs.length b) better
    rw [Nat.mul_succ] at le
    have := sum_limit other
    omega
  · intro equal
    rw [equal] at best
    exact Nat.le_of_add_le_add_left best

/-- When zero weights are tied in favor of packages, a cost-optimal
    profile can still leave a hole. -/
theorem gap : encode [0,0] 2 = [2,1] ∧ complete [0,0] 2 = [1,1] := by decide +kernel

end RCompress.PrefixCode.PM
