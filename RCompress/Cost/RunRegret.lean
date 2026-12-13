import RCompress.Cost.RunOptimal

namespace RCompress.Brotli.Run

variable {r d q m n t i : Nat}

def RealPrices (r d q : Nat) :=
  0 < d ∧ ((r = 4 ∧ q ≤ 7) ∨ (r = 8 ∧ q ≤ 8))

theorem RealPrices.base (p : RealPrices r d q) : 2 ≤ r := by unfold RealPrices at p;omega

theorem coverEarly (p : RealPrices r d q) (t : Nat) :
    q*t ≤ d*capacity r t ∨ (r = 4 ∧ t = 1 ∧ d = 1 ∧ q = 7) := by
  have ge1 := p.1
  rcases p.2 with ⟨rfl,cap⟩|⟨rfl,cap⟩
  · cases t with
    | zero => left;simp
    | succ t =>
      cases t with
      | zero =>
        rw [first,Nat.mul_one,Nat.mul_add,Nat.mul_succ];omega
      | succ t =>
        left
        have grow (j : Nat) : 7*(j+2) ≤ capacity 4 (j+2) := by
          induction j with
          | zero => decide
          | succ j ih =>
            change _ ≤ capacity 4 (j+2+1)
            rw [capacity.eq_2]
            omega
        exact Nat.le_trans (Nat.mul_le_mul_right _ cap)
          (Nat.le_trans (grow t) (Nat.le_mul_of_pos_left _ ge1))
  · left
    have grow (j : Nat) : 8*j ≤ capacity 8 j := by
      induction j with
      | zero => simp
      | succ j ih => have := step (by decide : 2 ≤ 8) j;omega
    exact Nat.le_trans (Nat.mul_le_mul_right _ cap)
      (Nat.le_trans (grow t) (Nat.le_mul_of_pos_left _ ge1))

def threshold (r n m d q : Nat) :=
  let t := levels r (n-m)
  if t = 0 then 0
  else if r = 4 ∧ t = 2 ∧ d = 1 ∧ q = 7 then
    if n-m ≤ 14 then 0 else 2
  else if d*(n-m-capacity r (t-1)) < q then t-1 else t

theorem paired (hr : 2 ≤ r) (le : m ≤ n) (eq : levels r (n-m) = t+1) (d q : Nat) :
    capacity r t < n-m ∧
    price r n m d q t = d*m + d*(n-m-capacity r t) + q*t ∧
    price r n m d q (t+1) = d*m + q*t + q := by
  have large : 3 ≤ n-m := by
    by_cases small : n-m < 3
    · simp [levels,small] at eq
    · omega
  have before := mt (level_iff (k := t) hr large).mpr (by omega)
  have full := (level_iff hr large).mp (Nat.le_of_eq eq)
  have pre : literals r n m t = m+(n-m-capacity r t) := by
    rw [(unsaturated hr (show t < levels r (n-m) by omega)).1];omega
  have last : literals r n m (t+1) = m := by
    rw [literals,repeats,ite_eq_right (by omega)];omega
  rw [price,pre,Nat.mul_add,price,last,Nat.mul_succ]
  exact ⟨by omega,rfl,by omega⟩

/-- One marginal comparison replaces a three-way price comparison.
    The only exception is the seven-bit digit against one-bit literals
    at the second radix-four step. -/
theorem threshold_price (p : RealPrices r d q) (le : m ≤ n) :
    let k := threshold r n m d q
    let f := price r n m d q
    let t := levels r (n-m)
    k ≤ t ∧ f k = min (f 0) (min (f (t-1)) (f t)) ∧ f t ≤ f k + 7 := by
  simp only [threshold]
  cases eq : levels r (n-m) with
  | zero => simp
  | succ t =>
    obtain ⟨before,a,b⟩ := paired p.base le eq d q
    have full : price r n m d q 0 = d*m + d*(n-m-capacity r t) + d*capacity r t := by
      rw [price,early,Nat.mul_zero,Nat.add_zero,← Nat.mul_add,← Nat.mul_add]
      congr 1;omega
    have pos := Nat.mul_pos p.1 (show 0 < n-m-capacity r t by omega)
    have max : q ≤ 8 := by unfold RealPrices at p;omega
    simp only [Nat.succ_ne_zero,↓reduceIte,Nat.add_sub_cancel]
    split
    next special =>
      obtain ⟨rfl,k,rfl,rfl⟩ := special
      have t1 : t = 1 := by omega
      subst t
      rw [first] at full a before
      simp only [Nat.reduceAdd,Nat.reduceMul,Nat.one_mul] at full a b before ⊢
      split <;> omega
    next regular =>
      have low := (coverEarly p t).resolve_right (by intro bad;exact regular (by omega))
      split <;> omega

theorem by_threshold {l k : Nat} (p : RealPrices r d q) (mix : Mix r n l k) (low : m ≤ l) :
    price r n m d q (threshold r n m d q) ≤ d*l + q*k ∧
    price r n m d q (levels r (n-m)) ≤ d*l + q*k + 7 := by
  have le := Nat.le_trans low (mix.bound p.base).1
  obtain ⟨_,eq,worst⟩ := threshold_price p le
  obtain ⟨i,cap,a,b⟩ := covers p.base mix low
  obtain ⟨j,jmem,cheap⟩ := corners p.base d q cap
  have bound : price r n m d q i ≤ d*l + q*k :=
    Nat.add_le_add (Nat.mul_le_mul_left _ b) (Nat.mul_le_mul_left _ a)
  simp [options] at jmem
  rcases jmem with rfl|rfl|rfl <;> omega

theorem sharp :
    price 4 8 1 1 7 (levels 4 (8-1)) = price 4 8 1 1 7 (threshold 4 8 1 1 7) + 7 ∧
    price 8 11 0 1 8 (levels 8 (11-0)) = price 8 11 0 1 8 (threshold 8 11 0 1 8) + 7 := by
  decide +kernel

end RCompress.Brotli.Run
