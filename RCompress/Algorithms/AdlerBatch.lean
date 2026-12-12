import RCompress.Checksum.Adler

namespace RCompress.Adler

/-- Saturating data attain both polynomial bounds at once. -/
theorem exact_ff (s : Pair) (n : Nat) :
    let out := raw s (List.replicate n 255)
    out.a = s.a+255*n ∧ 2*out.b = boundB s n := by
  induction n with
  | zero => simp [raw,boundB]
  | succ n ih =>
    rw [List.replicate_succ',raw_append]
    change (add (raw s (List.replicate n 255)) 255).a = _ ∧
      2*(add (raw s (List.replicate n 255)) 255).b = _
    simp only [add,boundB, show (255 : UInt8).toNat = 255 by decide] at *
    rw [Nat.mul_add 255 n 1, Nat.mul_one, Nat.mul_add 2 n 1,Nat.mul_one,
      Nat.add_mul (2*n) 2, Nat.add_mul (255*n) 255, Nat.mul_add (255*n) (n+1) 1, Nat.mul_one]
    omega

def Safe (s : Pair) (n : Nat) := s.a + 255*n < 2^32 ∧ boundB s n < 2*2^32

instance (s : Pair) (n : Nat) : Decidable (Safe s n) := by unfold Safe; infer_instance

theorem safe_iff (s : Pair) (n : Nat) :
    Safe s n ↔ ∀ xs : Bytes, xs.length = n →
      (raw s xs).a < 2^32 ∧ (raw s xs).b < 2^32 := by
  constructor
  · rintro ⟨a,b⟩ xs rfl
    obtain ⟨left,right⟩ := raw_bound s xs
    omega
  · intro ok
    have witness := ok (List.replicate n 255) List.length_replicate
    obtain ⟨x,y⟩ := exact_ff s n
    unfold Safe
    omega

theorem safe_down {s : Pair} {i j : Nat} (le : i ≤ j) (safe : Safe s j) : Safe s i := by
  have term := Nat.mul_le_mul_right s.a (Nat.mul_le_mul_left 2 le)
  have scale := Nat.mul_le_mul (Nat.mul_le_mul_left 255 le) (Nat.add_le_add_right le 1)
  unfold Safe boundB at *
  omega

theorem universal : (∀ s, Safe (reduce s) 5552) ∧ ¬ Safe ⟨65520,65520⟩ 5553 := by
  exact ⟨fun s => (safe_iff ..).mpr fun xs len => safe32 (by omega) s,by decide +kernel⟩

theorem unsafe_long (s : Pair) : ¬ Safe s 5804 := by
  unfold Safe boundB
  omega

/-- Dyadic search in a known safe/unsafe bracket, one test per bit. -/
def seek (s : Pair) (lo : Nat) : Nat → Nat
  | 0 => lo
  | b+1 =>
    let mid := lo + 2^b
    seek s (if Safe s mid then mid else lo) b

theorem seek_spec {s : Pair} (b lo : Nat) (lower : Safe s lo)
    (upper : ¬ Safe s (lo+2^b)) :
    Safe s (seek s lo b) ∧ ¬ Safe s (seek s lo b + 1) := by
  induction b generalizing lo with
  | zero => exact ⟨lower,upper⟩
  | succ b ih =>
    rw [seek]
    split
    next ok =>
      apply ih _ ok
      rw [show lo + 2^b + 2^b = lo + 2^(b+1) by rw [Nat.pow_succ]; omega]
      exact upper
    next hi => exact ih lo lower hi

def batchSize (s : Pair) := seek (reduce s) 5552 8

theorem maximal (s : Pair) (n : Nat) :
    Safe (reduce s) n ↔ n ≤ batchSize s := by
  have eq : ¬ Safe (reduce s) (5552 + 2^8) :=
    fun ok => unsafe_long _ (safe_down (by decide : 5804 ≤ 5552+2^8) ok)
  obtain ⟨safe,bad⟩ := seek_spec 8 5552 (universal.1 s) eq
  constructor
  · intro ok
    by_cases le : n ≤ batchSize s
    · exact le
    · exact False.elim (bad (safe_down (Nat.lt_of_not_ge le) ok))
  · exact fun le => safe_down le safe

theorem range (s : Pair) : 5552 ≤ batchSize s ∧ batchSize s ≤ 5803 := by
  have low := (maximal s 5552).mp (universal.1 s)
  have hi := mt (maximal s 5804).mpr (unsafe_long _)
  omega

theorem start_size : batchSize start = 5803 := by decide +kernel

/-- Consume a slice per batch, then reduce the two accumulators. -/
def grouped (adaptive : Bool) (s : Pair) (xs : Bytes) : Pair :=
  if xs = [] then s
  else
    let n := if adaptive then batchSize s else 5552
    grouped adaptive (reduce (raw s (xs.take n))) (xs.drop n)
termination_by xs.length
decreasing_by
  have := range s
  have : 0 < xs.length := List.length_pos_iff.mpr (by assumption)
  rw [List.length_drop]
  split <;> omega

theorem grouped_eq (adaptive : Bool) (s : Pair) (xs : Bytes) :
    grouped adaptive (reduce s) xs = run (reduce s) xs := by
  rw [grouped]
  split
  next e => subst xs; rfl
  next ne =>
    let n := if adaptive then batchSize (reduce s) else 5552
    have pos : 0 < n := by unfold n; have := range (reduce s); split <;> omega
    rw [grouped_eq]
    have e := run_append (reduce s) (xs.take n) (xs.drop n)
    rw [List.take_append_drop] at e
    have same : reduce (raw (reduce s) (xs.take n)) = reduce (raw s (xs.take n)) := by
      rw [defer,defer s]
      simp [reduce]
    rw [same,defer s]
    exact e.symm
termination_by xs.length
decreasing_by
  rw [List.length_drop]
  have : 0 < xs.length := List.length_pos_iff.mpr (by assumption)
  have := range (reduce s)
  split <;> omega

def checksum (xs : Bytes) := value (grouped false start xs)

theorem checksum_eq (xs : Bytes) : checksum xs = digest xs :=
  congrArg value (grouped_eq false start xs)

end RCompress.Adler
