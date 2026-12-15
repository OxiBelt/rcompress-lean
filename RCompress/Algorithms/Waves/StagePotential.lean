import RCompress.Algorithms.Waves.WaveCapacity

namespace RCompress.LZ.Wave.Uniform

/-- Extra capacity beyond the first byte per issue. -/
def gain (d : Nat) := 2^d-1
def bonus (r s : Nat) := s/r * gain r + gain (s%r)

theorem gain_add_one (k : Nat) : gain k + 1 = 2^k :=
  Nat.sub_add_cancel (Nat.pow_pos (by decide))

theorem safe (i j : Nat) : gain i + gain j ≤ gain (i+j) := by
  have h := Nat.mul_le_mul_right (gain i) (show 1 ≤ 2^j from Nat.pow_pos (by decide))
  rw [Nat.one_mul] at h
  have rhs : 2^j*2^i = 2^j*gain i + 2^j := by
    rw [← Nat.mul_succ,Nat.succ_eq_add_one,gain_add_one]
  have x := gain_add_one j
  have y := gain_add_one (i+j)
  rw [Nat.pow_add,Nat.mul_comm] at y
  omega

theorem overshoot (t u v : Nat) :
    gain (t+u) + gain (t+v) ≤ gain (t+(u+v)) + gain t := by
  have h : 2^u+2^v ≤ 2^(u+v)+1 := by
    have := safe u v
    have := gain_add_one u
    have := gain_add_one v
    have := gain_add_one (u+v)
    omega
  have q := Nat.mul_le_mul_left (2^t) h
  rw [Nat.mul_add,Nat.mul_add,Nat.mul_one,← Nat.pow_add,← Nat.pow_add,← Nat.pow_add] at q
  have := gain_add_one (t+u)
  have := gain_add_one (t+v)
  have := gain_add_one (t+(u+v))
  have := gain_add_one t
  omega

theorem carry {r i j : Nat} (a : i ≤ r) (b : j ≤ r) (full : r ≤ i+j) :
    gain i + gain j ≤ gain r + gain (i+j-r) := by
  have eq := overshoot (i+j-r) (r-j) (r-i)
  rwa [show i+j-r+(r-j) = i by omega,show i+j-r+(r-i) = j by omega,
    show i+j-r+(r-j+(r-i)) = r by omega] at eq

theorem exact {r b : Nat} (pos : 0 < r) (q : Nat) (small : b < r) :
    bonus r (q*r+b) = q*gain r + gain b := by
  rw [bonus,Nat.mul_comm q r,Nat.mul_add_div pos,Nat.div_eq_of_lt small,Nat.add_zero,
    Nat.mul_add_mod_self_left,Nat.mod_eq_of_lt small]

end RCompress.LZ.Wave.Uniform

namespace RCompress.LZ.Wave.Uniform

theorem charge {r d : Nat} (limit : d ≤ r) (s : Nat) :
    bonus r s + gain d ≤ bonus r (s+d) := by
  by_cases pos : 0 < r
  · let q := s/r
    let b := s%r
    have eq : s = q*r+b := by unfold q b;rw [Nat.mul_comm,Nat.div_add_mod]
    have rem : b < r := Nat.mod_lt _ pos
    rw [eq,exact pos _ rem]
    by_cases short : b+d < r
    · rw [Nat.add_assoc (q*r) b d,exact pos _ short]
      have := safe b d
      omega
    · have high : b+d-r < r := by omega
      rw [show q*r+b+d = (q+1)*r+(b+d-r) by rw [Nat.succ_mul];omega,
        exact pos _ high,Nat.succ_mul]
      have := carry (Nat.le_of_lt rem) limit (by omega)
      omega
  · rw [show d = 0 by omega];exact Nat.le_refl _

theorem increasing {r u v : Nat} (pos : 0 < r) (le : u ≤ v) :
    bonus r u + (v-u) ≤ bonus r v := by
  induction le with
  | refl => simp
  | @step j h ih =>
    have g : gain 1 = 1 := rfl
    have next := charge (d := 1) pos j
    rw [g] at next
    rw [Nat.succ_eq_add_one];omega

end RCompress.LZ.Wave.Uniform

namespace RCompress.LZ.Wave.Uniform

def slots (depths : List Nat) := (depths.map (fun d => 2^d)).sum

theorem ceiling {r : Nat} {ds : List Nat} (ok : ∀ d ∈ ds, d ≤ r) :
    slots ds ≤ ds.length + bonus r ds.sum := by
  induction ds with
  | nil =>
    have : slots [] = 0 := rfl
    rw [this];omega
  | cons d ds ih =>
    obtain ⟨limit,rest⟩ := List.forall_mem_cons.mp ok
    have c := charge limit ds.sum
    have h := ih rest
    have := gain_add_one d
    rw [List.length_cons,List.sum_cons,Nat.add_comm d ds.sum,
      show slots (d::ds) = 2^d+slots ds from rfl]
    omega

theorem group (r s : Nat) : bonus r (s+r) = bonus r s + gain r := by
  cases r with
  | zero => rfl
  | succ r =>
    let w := r+1
    have pos : 0 < w := Nat.succ_pos r
    have eq : s = (s/w)*w+s%w := by rw [Nat.mul_comm,Nat.div_add_mod]
    have rem := Nat.mod_lt s pos
    change bonus w (s+w) = bonus w s + _
    generalize hx : s/w = q, hy : s%w = j at eq rem
    rw [eq,show q*w+j+w = (q+1)*w+j by rw [Nat.succ_mul];omega,
      exact pos _ rem,exact pos _ rem,Nat.succ_mul]
    change _ = _ + gain w
    omega

def fill (r s : Nat) : Nat → List Nat
  | 0 => []
  | m+1 => min r s :: fill r (s-r) m

theorem attained {r m s : Nat} (possible : s ≤ m*r) :
    let ds := fill r s m
    ds.length = m ∧ ds.sum = s ∧ (∀ d ∈ ds, d ≤ r) ∧ slots ds = m+bonus r s := by
  induction m generalizing s with
  | zero =>
    rw [Nat.zero_mul] at possible
    rw [Nat.eq_zero_of_le_zero possible]
    simp [fill,slots,bonus,gain]
  | succ m ih =>
    rw [Nat.succ_mul] at possible
    obtain ⟨count,sum,ok,cap⟩ := ih (s := s-r) (by omega)
    dsimp only
    rw [fill,List.length_cons,List.sum_cons,List.forall_mem_cons,
      show slots (min r s :: fill r (s-r) m) = 2^(min r s)+slots (fill r (s-r) m) from rfl]
    refine ⟨by omega,by omega,⟨Nat.min_le_left ..,ok⟩,?_⟩
    by_cases big : r ≤ s
    · have eq := group r (s-r)
      rw [Nat.sub_add_cancel big] at eq
      have := gain_add_one r
      rw [Nat.min_eq_left big]
      omega
    · have h := exact (r := r) (by omega) 0 (show s < r by omega)
      simp only [Nat.zero_mul,Nat.zero_add] at h
      rw [Nat.sub_eq_zero_of_le (by omega : s ≤ r)] at cap ⊢
      have := gain_add_one s
      rw [Nat.min_eq_right (by omega)]
      have zero : bonus r 0 = 0 := by simp [bonus,gain]
      omega

end RCompress.LZ.Wave.Uniform
