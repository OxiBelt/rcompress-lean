import RCompress.Cost.PinFront
import RCompress.Pipeline.StridePhases

namespace RCompress.PhaseCache

/-- Last k requests, oldest first. When k is below the period, these
    keys are distinct and describe insertion on every miss with LRU. -/
def recent (p k : Nat) : Trace := fun i =>
  (List.range' (i-k) (min k i)).map (· % p)

variable {p k i x : Nat}

theorem member : x ∈ recent p k i ↔ ∃ j, i-k ≤ j ∧ j < i ∧ x = j%p := by
  simp only [recent,List.mem_map,List.mem_range',Nat.one_mul]
  constructor
  · rintro ⟨j,⟨u,h,rfl⟩,rfl⟩
    exact ⟨_,by omega,by omega,rfl⟩
  · rintro ⟨j,lo,hi,rfl⟩
    exact ⟨j,⟨j-(i-k),by omega,by omega⟩,rfl⟩

theorem admissible (p k : Nat) : Legal p k (recent p k) := by
  constructor
  · simp [recent]
  · intro i;rw [recent,List.length_map,List.length_range'];omega
  · intro i x mem
    obtain ⟨j,h,a,rfl⟩ := member.mp mem
    rw [List.mem_cons,member]
    by_cases same : j = i
    · left;rw [same]
    · right;exact ⟨j,by omega,by omega,rfl⟩

theorem distinct {j : Nat} (pos : 0 < p) (lt : j < i) (diff : i-j < p) :
    i%p ≠ j%p := by
  intro eq
  have hd := (LZ.Exchange.equalAfter pos 1 j (i-j)).mp (by
    rw [Nat.add_sub_of_le (by omega),Nat.one_mul,Nat.one_mul];exact eq.symm)
  simp only [LZ.Exchange.quota,Nat.gcd_one_right,Nat.div_one] at hd
  exact Nat.not_le_of_gt diff (Nat.le_of_dvd (by omega) hd)

theorem unique (short : k < p) (i : Nat) : (recent p k i).Nodup := by
  unfold recent List.Nodup
  rw [List.pairwise_map]
  apply (List.pairwise_lt_range' 1).imp_of_mem
  intro a b x y lt
  obtain ⟨u,h,rfl⟩ := List.mem_range'.mp x
  obtain ⟨v,j,rfl⟩ := List.mem_range'.mp y
  exact Ne.symm (distinct (by omega : 0 < p) lt (by omega))

theorem thrash (short : k < p) (n : Nat) : hits (recent p k) p 0 n = 0 := by
  rw [hits,served,List.length_eq_zero_iff,List.filter_eq_nil_iff]
  intro i _
  simp only [Nat.zero_add,decide_eq_true_eq,member]
  rintro ⟨j,a,b,eq⟩
  exact distinct (by omega) b (by omega) eq

end RCompress.PhaseCache
