import RCompress.Formats.Zstd.WindowGrid

namespace RCompress.Zstd.Grid

variable {n m i : Nat}

/-- The ceiling is the lower adjoint of the advertised size grid. -/
theorem adjoint : ceiling n ≤ i ↔ n ≤ windowSize i := by
  rw [ceiling]
  split
  next small =>
    have := monotone (Nat.zero_le i)
    rw [zero] at this
    omega
  next large =>
    obtain ⟨lo,hi⟩ := bracket (by omega : 1024 ≤ n-1)
    constructor
    · intro le
      have := monotone le
      omega
    · intro le
      have := order.mp (Nat.le_trans lo (Nat.le_trans (Nat.sub_le ..) le))
      by_cases eq : previous (n-1) = i
      · rw [eq] at lo; omega
      omega

theorem enough (n : Nat) : n ≤ windowSize (ceiling n) := adjoint.mp (Nat.le_refl _)

theorem retract (i : Nat) : ceiling (windowSize i) = i := by
  exact Nat.le_antisymm (adjoint.mpr (Nat.le_refl _)) (order.mp (enough _))

theorem grows (le : m ≤ n) : ceiling m ≤ ceiling n :=
  adjoint.mpr (Nat.le_trans le (enough n))

theorem at_http : ceiling n ≤ 104 ↔ n ≤ httpMax := by rw [adjoint,http]

theorem encodable : ceiling n < 256 ↔ n ≤ 4123168604160 := by
  rw [← maximum,← adjoint]; omega

theorem jumps (n : Nat) :
    ceiling (n+1) = ceiling n + if windowSize (ceiling n) = n then 1 else 0 := by
  have first := enough n
  have lower : ceiling n ≤ ceiling (n+1) := grows (Nat.le_succ n)
  split
  next same =>
    have step := succ (ceiling n)
    have pos := positive (ceiling n/8)
    have right : ceiling (n+1) ≤ ceiling n+1 := adjoint.mpr (by omega)
    have strict : ¬ceiling (n+1) ≤ ceiling n := by rw [adjoint]; omega
    omega
  next diff =>
    have := adjoint.mpr (by omega : n+1 ≤ windowSize (ceiling n))
    omega

theorem one_byte (le : m ≤ n+1) : ceiling m ≤ ceiling n+1 := by
  have := grows le
  rw [jumps] at this
  split at this <;> omega

theorem gap (n : Nat) :
    windowSize (ceiling (n+1)) - windowSize (ceiling n) =
      if windowSize (ceiling n) = n then tick (ceiling n/8) else 0 := by
  rw [jumps]
  split
  · rw [succ]; omega
  · simp

/-- The strongest uniform ratio using n−1. Equality occurs just
    beyond every power of two starting at 1024. -/
theorem rounding (large : 1024 < n) :
    8*windowSize (ceiling n) ≤ 9*(n-1) := by
  rw [ceiling,ite_eq_right (by omega)]
  have left := (bracket (by omega : 1024 ≤ n-1)).1
  let i := previous (n-1)
  have inside : 8*tick (i/8) ≤ windowSize i := by
    rw [form]
    exact Nat.mul_le_mul_right _ (by omega)
  rw [succ]
  unfold i at inside
  omega

theorem sharp (e : Nat) :
    8*windowSize (ceiling (windowSize (8*e)+1)) = 9*windowSize (8*e) := by
  rw [jumps,retract,ite_eq_left rfl,succ,form,Nat.mul_mod_right]
  omega

/-- Return failure if no single byte can represent an admissible
    window below the caller's cap. -/
def choose (n cap : Nat) : Option UInt8 :=
  let i := ceiling n
  if i < 256 && windowSize i ≤ cap then some i.toUInt8 else none

theorem choose_exact {b : UInt8} {cap : Nat} :
    choose n cap = some b ↔
      n ≤ windowSize b.toNat ∧ windowSize b.toNat ≤ cap ∧
      ∀ d : UInt8, n ≤ windowSize d.toNat → b.toNat ≤ d.toNat := by
  unfold choose
  simp only [Bool.and_eq_true,decide_eq_true_eq]
  constructor
  · intro got
    split at got
    next ok =>
      cases got
      rw [UInt8.toNat_ofNat',Nat.mod_eq_of_lt ok.1]
      exact ⟨enough _,ok.2,fun d le => adjoint.mpr le⟩
    next => contradiction
  · rintro ⟨a,bound,min⟩
    have lo := adjoint.mpr a
    have fit := Nat.lt_of_le_of_lt lo b.toNat_lt
    have rank : (ceiling n).toUInt8.toNat = ceiling n := Nat.mod_eq_of_lt fit
    have big := min (ceiling n).toUInt8 (by rw [rank]; exact enough _)
    rw [rank] at big
    rw [ite_eq_left ⟨fit,Nat.le_trans (monotone lo) bound⟩,Nat.le_antisymm lo big]
    exact congrArg some (show UInt8.ofNat b.toNat = b from UInt8.ofNat_toNat)

end RCompress.Zstd.Grid
