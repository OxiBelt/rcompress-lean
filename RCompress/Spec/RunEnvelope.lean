import RCompress.Cost.RunCapacity

namespace RCompress.Brotli.Run

/-- Independent accounting for direct and whole-chain segments of
    one homogeneous run. It permits even adjacent independent chains,
    a relaxation of actual syntax. -/
inductive Mix (r : Nat) : Nat → Nat → Nat → Prop where
  | empty : Mix r 0 0 0
  | literal {n l k} : Mix r n l k → Mix r (n+1) (l+1) k
  | chain {c ds n l k} : Digits r ds c → Mix r n l k → Mix r (c+n) l (ds.length+k)

variable {r n l k j m : Nat}

theorem Mix.bound (hr : 2 ≤ r) (mix : Mix r n l k) :
    l ≤ n ∧ (n = l ∨ 3 ≤ n-l) ∧ n-l ≤ capacity r k := by
  induction mix with
  | empty => simp
  | literal _ ih => omega
  | @chain c ds n l k digits _ ih =>
    have := upper digits
    have := digits.lower
    have := pool hr ds.length k
    omega

def levels (r count : Nat) := if count < 3 then 0 else (digits r count).length

theorem level_iff (hr : 2 ≤ r) (large : 3 ≤ n) :
    levels r n ≤ k ↔ n ≤ capacity r k := by
  rw [levels,ite_eq_right (by omega),depth_iff hr large]

theorem reach (hr : 2 ≤ r) (large : 3 ≤ n) : n ≤ capacity r (levels r n) :=
  (level_iff hr large).mp (Nat.le_refl _)

theorem fewer (hr : 2 ≤ r) (le : m ≤ n) : levels r m ≤ levels r n := by
  by_cases short : m < 3
  · rw [levels,ite_eq_left short];exact Nat.zero_le _
  · exact (level_iff hr (by omega)).mpr (Nat.le_trans le (reach hr (by omega)))

/-- Number covered by repeat codes. Hold back the required direct
    symbols before inspecting the repeat budget. -/
def repeats (r free k : Nat) :=
  if free < 3 then 0 else min free (capacity r k)

def literals (r n mandatory k : Nat) := n-repeats r (n-mandatory) k

theorem attained (hr : 2 ≤ r) (ok : k ≤ levels r n) :
    (k = 0 ∧ repeats r n k = 0) ∨
    (0 < k ∧ 3 ≤ repeats r n k ∧ (digits r (repeats r n k)).length = k) := by
  by_cases empty : k = 0
  · subst k;left;simp [repeats,capacity]
  have large : 3 ≤ n := by
    by_cases h : n < 3
    · rw [levels,ite_eq_left h] at ok;omega
    · omega
  have bound := ge r (show 0 < k by omega)
  have amount : 3 ≤ repeats r n k := by rw [repeats,ite_eq_right (by omega)];omega
  have low : capacity r (k-1) < n :=
    Nat.lt_of_not_ge fun enough => by
      have := (level_iff hr large).mpr enough;omega
  have growth := step hr (k-1)
  rw [Nat.sub_add_cancel (by omega : 1 ≤ k)] at growth
  have high : repeats r n k ≤ capacity r k := by unfold repeats;split <;> omega
  have exceeds : capacity r (k-1) < repeats r n k := by
    rw [repeats,ite_eq_right (by omega)];omega
  have hi := (depth_iff hr amount).mpr high
  have lo := mt (depth_iff (k := k-1) hr amount).mp (Nat.not_le_of_lt exceeds)
  exact .inr ⟨by omega,amount,by omega⟩

theorem valid (hr : 2 ≤ r) (minimum : m ≤ n) (ok : k ≤ levels r (n-m)) :
    m ≤ literals r n m k ∧ Mix r n (literals r n m k) k := by
  have direct (p : Nat) : Mix r p p 0 := by
    induction p with
    | zero => exact .empty
    | succ p ih => exact .literal ih
  have le : repeats r (n-m) k ≤ n-m := by unfold repeats;split <;> omega
  unfold literals
  refine ⟨by omega,?_⟩
  rcases attained hr ok with ⟨rfl,eq⟩|⟨_,size,count⟩
  · rw [eq,Nat.sub_zero];exact direct n
  have got := Mix.chain (digits_spec hr _ size) (direct (n-repeats r (n-m) k))
  rwa [count,Nat.add_zero,Nat.add_sub_of_le (by omega : repeats r (n-m) k ≤ n)] at got

theorem covers (hr : 2 ≤ r) (mix : Mix r n l k) (minimum : m ≤ l) :
    ∃ i ≤ levels r (n-m), i ≤ k ∧ literals r n m i ≤ l := by
  obtain ⟨direct,amount,le⟩ := mix.bound hr
  rcases amount with eq|long
  · exact ⟨0,Nat.zero_le _,Nat.zero_le _,by unfold literals;omega⟩
  refine ⟨levels r (n-l),fewer hr (by omega),(level_iff hr long).mpr le,?_⟩
  have := reach hr long
  rw [literals,repeats,ite_eq_right (by omega)];omega

theorem staircase (hr : 2 ≤ r) (lt : j < k) (ok : k ≤ levels r (n-m)) :
    literals r n m k < literals r n m j := by
  have small := monotone hr (show j+1 ≤ k from lt)
  have gain := step hr j
  have large : 3 ≤ n-m := by
    by_cases e : n-m < 3
    · rw [levels,ite_eq_left e] at ok;omega
    · omega
  have limited : capacity r j < n-m :=
    Nat.lt_of_not_ge fun bound => by
      have := (level_iff hr large).mpr bound;omega
  simp only [literals,repeats,show ¬n-m < 3 by omega,↓reduceIte]
  omega

end RCompress.Brotli.Run
