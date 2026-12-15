import RCompress.Algorithms.Waves.QuotientRanks

namespace RCompress.LZ.Wave.Rebase.Uniform.Curve

def feeAt (g : Curve) (i : Nat) :=
  if i ≤ g.pivot then g.fee i else g.fee g.pivot - (i-g.pivot)

def point (g : Curve) (i : Nat) : Nat × Nat :=
  let b := g.feeAt i
  (rounds b g.mass,b)

def list (g : Curve) (hi : Nat) := (List.range' 1 (g.rank hi)).map g.point

variable {g : Curve} {k b hi i : Nat}

theorem value (valid : g.Live) (k : Nat) : g.feeAt (g.rank k) = g.fee k := by
  by_cases small : k ≤ g.pivot
  · rw [rank,ite_eq_left small,feeAt,ite_eq_left small]
  · have le := Nat.le_of_not_ge small
    have order := cheaper g (pivot_pos valid) le
    rw [tail_eq _ le,feeAt]
    split
    next tie =>
      rw [show g.pivot+(g.fee g.pivot-g.fee k) = g.pivot by omega];omega
    next => omega

theorem first (valid : g.Live) (pos : 0 < k) :
    g.record k ↔ rounds (g.fee k) g.mass = k := by
  have live : 0 < g.fee k := Nat.lt_of_lt_of_le valid.2 (Nat.le_max_left ..)
  have prior := ((invert (g := g) pos live).mp (Nat.le_refl _)).2
  have nz := positive valid.1 (g.fee k)
  rw [record,decide_eq_true_eq]
  constructor
  · rintro (one|lt)
    · omega
    · by_cases yes : 0 < k-1
      · have no : ¬ rounds (g.fee k) g.mass ≤ k-1 := fun r => Nat.not_le_of_lt lt
          ((invert (g := g) yes live).mpr ⟨Nat.le_max_left ..,r⟩)
        omega
      · omega
  · intro eq
    by_cases one : k = 1
    · exact .inl one
    · right
      have pos' : 0 < k-1 := by omega
      exact Nat.lt_of_not_ge fun wrong =>
        (Nat.not_le_of_gt (by omega : k-1 < rounds (g.fee k) g.mass))
          (((invert (g := g) pos' live).mp wrong).2)

theorem rank_pos (valid : g.Live) (pos : 0 < k) : 0 < g.rank k := by
  have := pivot_pos valid
  rw [rank];split <;> omega

theorem ascending (valid : g.Live) (le : k ≤ hi) : g.rank k ≤ g.rank hi := by
  induction hi with
  | zero => exact Nat.le_of_eq (congrArg _ (Nat.eq_zero_of_le_zero le))
  | succ n ih =>
    by_cases endAt : k = n+1
    · exact Nat.le_of_eq (congrArg _ endAt)
    · rw [advance valid];exact Nat.le_trans (ih (by omega)) (Nat.le_add_right ..)

theorem witness (valid : g.Live) (pos : 0 < i) (fit : i ≤ g.rank hi) :
    ∃ k, 0 < k ∧ k ≤ hi ∧ g.record k ∧ g.rank k = i := by
  induction hi with
  | zero => simp [rank] at fit;omega
  | succ n ih =>
    by_cases early : i ≤ g.rank n
    · obtain ⟨k,p,le,r,eq⟩ := ih early
      exact ⟨k,p,Nat.le_succ_of_le le,r,eq⟩
    · rw [advance valid] at fit
      have r : g.record (n+1) := by split at fit <;> first | assumption | omega
      rw [ite_eq_left r] at fit
      exact ⟨_,Nat.succ_pos _,Nat.le_refl _,r,by rw [advance valid,ite_eq_left r];omega⟩

end RCompress.LZ.Wave.Rebase.Uniform.Curve

namespace RCompress.LZ.Wave.Rebase.Uniform.Curve

variable {g : Curve} {k b hi i : Nat}

theorem reverse (valid : g.Live) (pos : 0 < k) (hit : g.record k) :
    g.point (g.rank k) = (k,g.fee k) := by
  rw [point,value valid]
  rw [(first valid pos).mp hit]

theorem lookup (valid : g.Live) (pos : 0 < i) (fit : i ≤ g.rank hi) :
    let x := g.point i
    0 < x.1 ∧ x.1 ≤ hi ∧ g.record x.1 ∧ g.rank x.1 = i ∧ x.2 = g.fee x.1 := by
  obtain ⟨k,p,le,r,rfl⟩ := witness valid pos fit
  rw [reverse valid p r]
  exact ⟨p,le,r,rfl,rfl⟩

theorem table (valid : g.Live) (hi : Nat) :
    g.list hi = (g.dense hi).map (fun k => (k,g.fee k)) := by
  induction hi with
  | zero => simp [list,dense,rank]
  | succ n ih =>
    rw [dense,List.range'_1_concat,List.filter_append,List.map_append,← dense,← ih,
      Nat.add_comm 1 n,list,advance valid]
    by_cases yes : g.record (n+1)
    · have eq := reverse valid (Nat.succ_pos n) yes
      rw [advance valid,ite_eq_left yes] at eq
      rw [ite_eq_left yes,List.range'_1_concat,List.map_append,Nat.add_comm 1 (g.rank n)]
      simp [list,eq,yes]
    · simp [list,yes]

theorem mem (valid : g.Live) :
    (k,b) ∈ g.list hi ↔ 0 < k ∧ k ≤ hi ∧ g.record k ∧ g.fee k = b := by
  rw [table valid,dense,List.mem_map]
  constructor
  · rintro ⟨x,hit,eq⟩
    cases eq
    have ⟨bound,ok⟩ := List.mem_filter.mp hit
    rw [List.mem_range'_1] at bound
    exact ⟨by omega,by omega,ok,rfl⟩
  · rintro ⟨p,l,hit,rfl⟩
    exact ⟨k,List.mem_filter.mpr ⟨List.mem_range'_1.mpr ⟨p,by omega⟩,hit⟩,rfl⟩

theorem size (g : Curve) (hi : Nat) : (g.list hi).length = g.rank hi := by
  rw [list,List.length_map,List.length_range']

end RCompress.LZ.Wave.Rebase.Uniform.Curve
