import RCompress.Algorithms.Waves.QuotientPrices

namespace RCompress.LZ.Wave.Rebase.Uniform.Curve

def Live (g : Curve) := 0 < g.mass ∧ 0 < g.base

/-- End of a prefix on which every step is strict. -/
def pivot (g : Curve) := min g.mass.sqrt g.stop

/-- Number of distinct record prices through the k-th multiple.
    Index zero denotes the empty prefix. -/
def rank (g : Curve) (k : Nat) :=
  if k ≤ g.pivot then k else g.pivot + (g.fee g.pivot - g.fee k)

variable {g : Curve} {a b n : Nat}

theorem root (valid : g.Live) : 0 < g.mass.sqrt := by
  have upper := Nat.lt_succ_sqrt g.mass
  have pos := valid.1
  by_cases zero : g.mass.sqrt = 0
  · rw [zero] at upper;omega
  · omega

theorem pivot_pos (valid : g.Live) : 0 < g.pivot :=
  Nat.lt_min.mpr ⟨root valid,positive valid.1 _⟩

theorem pivot_le (g : Curve) : g.pivot ≤ g.stop := Nat.min_le_right ..

theorem opened (valid : g.Live) (pos : 0 < a) (before : a < g.stop) :
    g.base < g.fee a := by
  have no : g.fee a ≠ g.base := fun h => Nat.not_le_of_lt before
    ((saturation valid.2 pos).mp h)
  have le : g.base ≤ g.fee a := Nat.le_max_left ..
  omega

theorem strict (valid : g.Live) (pos : 0 < a) (lt : a < b) (fit : b ≤ g.pivot) :
    g.fee b < g.fee a := by
  have before := opened valid pos (Nat.lt_of_lt_of_le lt (Nat.le_trans fit (pivot_le _)))
  have sub : b ≤ g.mass.sqrt := Nat.le_trans fit (Nat.min_le_left ..)
  have high := step pos (Nat.le_trans (Nat.mul_le_mul (by omega : a ≤ g.mass.sqrt)
    (by omega : a+1 ≤ g.mass.sqrt)) (Nat.sqrt_le g.mass))
  have low : rounds b g.mass ≤ rounds (a+1) g.mass := rounds_antitone (n := g.mass) (Nat.succ_pos _) lt
  unfold fee at *;omega

/-- Above floor(sqrt n), consecutive ceiling quotients differ by
    at most one. The strict upper square handles the seam case. -/
theorem slow (pos : 0 < a) (large : n.sqrt ≤ a) :
    rounds a n ≤ rounds (a+1) n+1 := by
  have sq : n < (a+1)*(a+1) := Nat.lt_of_lt_of_le (Nat.lt_succ_sqrt n)
    (Nat.mul_le_mul (by omega) (by omega))
  let q := rounds (a+1) n
  have upper : q ≤ a+1 := (rounds_le (Nat.succ_pos _)).mpr (Nat.le_of_lt sq)
  have bound : n ≤ q*(a+1) := LZ.capacity (Nat.succ_pos _) _
  change rounds a n ≤ q+1
  rw [rounds_le pos,Nat.succ_mul]
  rw [Nat.mul_succ] at bound
  rw [Nat.succ_mul,Nat.mul_succ] at sq
  by_cases small : q ≤ a
  · omega
  · rw [show q = a+1 by omega,Nat.succ_mul];omega

theorem close (valid : g.Live) (lo : g.pivot ≤ a) :
    g.fee a ≤ g.fee (a+1)+1 := by
  have pos := Nat.lt_of_lt_of_le (pivot_pos valid) lo
  by_cases last : g.stop ≤ a
  · have h := (saturation valid.2 pos).mpr last
    have l : g.base ≤ g.fee (a+1) := Nat.le_max_left ..
    omega
  · rw [pivot] at lo
    have := slow (n := g.mass) pos (by omega)
    unfold fee;omega

end RCompress.LZ.Wave.Rebase.Uniform.Curve

namespace RCompress.LZ.Wave.Rebase.Uniform.Curve

variable {g : Curve} {a b : Nat}

def record (g : Curve) (k : Nat) : Bool := decide (k = 1 ∨ g.fee k < g.fee (k-1))

def dense (g : Curve) (hi : Nat) := (List.range' 1 hi).filter g.record

theorem tail_eq (g : Curve) (h : g.pivot ≤ a) :
    g.rank a = g.pivot + (g.fee g.pivot - g.fee a) := by
  rw [rank];split
  next le => rw [Nat.le_antisymm le h,Nat.sub_self,Nat.add_zero]
  next => rfl

theorem advance (valid : g.Live) (k : Nat) :
    g.rank (k+1) = g.rank k + (if g.record (k+1) then 1 else 0) := by
  have pos := pivot_pos valid
  by_cases zero : k = 0
  · subst k
    rw [rank,ite_eq_left (show 0+1 ≤ g.pivot from pos),rank,ite_eq_left (Nat.zero_le _)]
    simp [record]
  have pk : 0 < k := by omega
  simp only [record,decide_eq_true_eq,Nat.add_sub_cancel]
  by_cases low : k+1 ≤ g.pivot
  · have less := strict valid pk (Nat.lt_succ_self _) low
    rw [rank,ite_eq_left low,rank,ite_eq_left (by omega : k ≤ g.pivot)]
    rw [ite_eq_left (Or.inr less)]
  · have high : g.pivot ≤ k := by omega
    rw [tail_eq _ (show g.pivot ≤ k+1 by omega),tail_eq _ high]
    have left := cheaper g pos high
    have right := cheaper g pk (show k ≤ k+1 by omega)
    have span := close valid high
    split <;> omega

theorem count (valid : g.Live) (hi : Nat) : (g.dense hi).length = g.rank hi := by
  induction hi with
  | zero => simp [dense,rank]
  | succ k ih =>
    rw [dense,List.range'_1_concat,List.filter_append,List.length_append,← dense,ih,
      advance valid,Nat.add_comm 1 k]
    by_cases h : g.record (k+1) <;> simp [h]

theorem small (valid : g.Live) (hi : Nat) : g.rank hi ≤ hi := by
  rw [← count valid]
  exact Nat.le_trans (List.length_filter_le ..) (Nat.le_of_eq List.length_range')

theorem root_bound (valid : g.Live) (hi : Nat) :
    g.rank hi ≤ 2*g.mass.sqrt+1 := by
  have pos := pivot_pos valid
  have root_le : g.pivot ≤ g.mass.sqrt := Nat.min_le_left ..
  by_cases short : hi ≤ g.pivot
  · exact Nat.le_trans (small valid _) (by omega)
  have le : g.pivot ≤ hi := by omega
  rw [tail_eq _ le]
  have below : g.base ≤ g.fee hi := Nat.le_max_left ..
  by_cases flat : g.stop ≤ g.pivot
  · rw [(saturation valid.2 pos).mpr flat];omega
  · have same : g.pivot = g.mass.sqrt := by rw [pivot] at *;omega
    have sq := Nat.lt_succ_sqrt g.mass
    have enough : rounds g.pivot g.mass ≤ g.pivot+2 := by
      rw [rounds_le pos,same,Nat.succ_mul,Nat.succ_mul]
      rw [Nat.succ_mul,Nat.mul_succ] at sq
      omega
    have fee := valid.2
    rw [Curve.fee]
    omega

end RCompress.LZ.Wave.Rebase.Uniform.Curve

namespace RCompress.LZ.Wave.Rebase.Uniform.Curve

theorem extremal {s : Nat} (pos : 0 < s) :
    let n := s*(s+2)
    let g := Curve.mk n 1
    g.Live ∧ n.sqrt = s ∧ g.rank n = 2*s+1 := by
  let n := s*(s+2)
  let g := Curve.mk n 1
  have enough : s ≤ n := Nat.le_mul_of_pos_right s (by omega)
  have live : 0 < n := Nat.lt_of_lt_of_le pos enough
  have square : n.sqrt = s := by
    apply Nat.le_antisymm
    · apply Nat.le_of_not_gt
      intro h
      have bound := Nat.le_trans (Nat.mul_le_mul h h) (Nat.sqrt_le n)
      change (s+1)*(s+1) ≤ s*(s+2) at bound
      rw [Nat.succ_mul,Nat.mul_succ,Nat.mul_succ,Nat.mul_succ] at bound;omega
    · apply Nat.le_of_not_gt
      intro h
      have bound := Nat.lt_of_lt_of_le (Nat.lt_succ_sqrt n) (Nat.mul_le_mul h h)
      exact Nat.not_lt_of_ge (Nat.mul_le_mul_left s (show s ≤ s+2 by omega)) bound
  have num : rounds 1 n = n := by rw [rounds,ite_eq_right (Nat.ne_of_gt live),Nat.div_one];omega
  have p : g.pivot = s := by
    change min n.sqrt (rounds 1 n) = s
    rw [square,num,Nat.min_eq_left enough]
  have hi : rounds s n = s+2 := by
    apply Nat.le_antisymm
    · rw [rounds_le pos,Nat.mul_comm];exact Nat.le_refl _
    · have h := LZ.capacity pos n
      change s*(s+2) ≤ _ at h
      rw [Nat.mul_comm s] at h
      exact Nat.le_of_mul_le_mul_right h pos
  have last := (rounds_le live).mpr (show n ≤ 1*n by omega)
  refine ⟨⟨live,Nat.zero_lt_one⟩,square,?_⟩
  change g.rank n = _
  rw [tail_eq _ (by omega),p]
  change s+(max 1 (rounds s n)-max 1 (rounds n n)) = _
  omega

end RCompress.LZ.Wave.Rebase.Uniform.Curve
