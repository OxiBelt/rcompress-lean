import RCompress.Prefix.ProfileCode

namespace RCompress.PrefixCode.Threshold.Cache

def probes (f : Nat → Nat) (i lo hi : Nat) : Nat → Nat
  | 0 => 0
  | fuel+1 =>
    if hi ≤ lo then 0 else
    let mid := (lo+hi+1)/2
    if f mid ≤ i then probes f i mid hi fuel + 1
    else probes f i lo (mid-1) fuel + 1

theorem bound (f : Nat → Nat) (i lo hi fuel : Nat) : probes f i lo hi fuel ≤ fuel := by
  induction fuel generalizing lo hi with
  | zero => exact Nat.zero_le _
  | succ fuel ih =>
    rw [probes]
    split
    next => exact Nat.zero_le _
    next => dsimp only; split <;> exact Nat.succ_le_succ (ih ..)

def reads (t : Cache) : Nat → Nat → Nat → Nat → Nat
  | 0,_,_,_ => 0
  | r+1,p,b,k =>
    let (a,i) := pick t r p b k
    probes (before t r b) k 0 (min b (2*p)) 8 + reads t r a (b-a) i

theorem reads_bound (t : Cache) (r p b k : Nat) : reads t r p b k ≤ r*8 := by
  induction r generalizing p b k with
  | zero => exact Nat.zero_le _
  | succ r ih =>
    rw [reads]
    cases pick t r p b k with
    | mk a i =>
      have := bound (before t r b) k 0 (min b (2*p)) 8
      have := ih a (b-a) i
      rw [Nat.succ_mul r 8]
      dsimp only
      omega

def cells (t : Cache) := (t.toList.map Array.size).sum

theorem slots (n : Nat) : cells (build n) = n*255 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    unfold cells at *
    simp [build,row_size,ih,Nat.succ_mul]

set_option exponentiation.threshold 20400 in
theorem field_bound {r k : Nat} (level : r < 10) (cap : k ≤ 254) :
    read (build 10) r k < 2^20400 := by
  have le : r+1 ≤ 10 := level
  rw [correct level cap,Series.prefix_correct le (Series.correct (by omega))]
  have hi : Series.top = 2^20400 := by rw [Series.top,Series.radix,← Nat.pow_mul]
  rw [← hi]
  exact Series.bounded (fun i lt => Series.sum_small le k lt)

theorem sizes : cells (build 10) * 255 * 80 = 52020000 := by
  rw [slots]

/-- Account in bits against ten independent fields in 56 bits.
    Assumes dense 36-bit keys. Threshold rows are unpacked for use. -/
theorem break_even (n : Nat) :
    52020000 + 36*n ≤ 56*n ↔ 2601000 ≤ n := by omega

end RCompress.PrefixCode.Threshold.Cache
