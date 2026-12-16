import RCompress.Algorithms.Waves.ProbeTabulation

namespace RCompress.LZ.Wave.Joint.Probe.Normal.DP
variable {α : Type}

def moves (ss : List (List α)) := (ss.map List.length).sum

theorem more (i : α) (ss : List (List α)) :
    moves (ss.map (i::·)) = moves ss+ss.length := by
  induction ss with
  | nil => rfl
  | cons q qs ih =>
    simp only [moves,List.map_cons,List.sum_cons,List.length_cons] at *
    omega

theorem twice (xs : List α) :
    2*moves (subsets xs) = xs.length*2^xs.length := by
  induction xs with
  | nil => rfl
  | cons i is ih =>
    have join (a b : List (List α)) : moves (a++b) = moves a + moves b := by
      rw [moves,List.map_append,List.sum_append];rfl
    rw [subsets,join,more,extent,List.length_cons,Nat.pow_succ,
      ← Nat.mul_assoc,Nat.succ_mul is.length (2^is.length)]
    omega

theorem transitions (n : Nat) :
    moves (subsets (edges n)) = n*2^n/2 := by
  have h := twice (edges n)
  simp only [edges,List.length_map,List.length_finRange] at h
  unfold edges
  omega

variable {n : Nat}

def comparisons (qs : List (Key n)) : Bank n → Nat
  | [] => 0
  | (ks,_)::tail => if qs = ks then 1 else 1+comparisons qs tail

theorem linear (qs : List (Key n)) (z : Bank n) : comparisons qs z ≤ z.length := by
  induction z with
  | nil => exact Nat.le_refl _
  | cons head z ih =>
    obtain ⟨ks,vs⟩ := head
    rw [comparisons,List.length_cons]
    split <;> omega

theorem bank (xs : List (Input n)) (d : Nat) :
    (run (subsets (edges n)) xs d).length ≤ 2^n := by
  cases d with
  | zero => exact Nat.two_pow_pos _
  | succ d =>
    rw [run,List.length_map]
    apply Nat.le_trans (List.length_filter_le ..)
    rw [extent,edges,List.length_map,List.length_finRange]
    exact Nat.le_refl _

theorem per_fetch (xs : List (Input n)) (d : Nat) (qs : List (Key n)) :
    comparisons qs (run (subsets (edges n)) xs d) ≤ 2^n :=
  Nat.le_trans (linear ..) (bank xs d)

end RCompress.LZ.Wave.Joint.Probe.Normal.DP
