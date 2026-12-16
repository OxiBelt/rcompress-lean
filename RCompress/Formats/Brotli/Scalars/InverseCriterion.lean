import RCompress.Formats.Brotli.Scalars.InverseLimits

namespace RCompress.Brotli.Scalars

def negate (p : Parameter) : Parameter :=
  ⟨(65536-p.val)%65536,Nat.mod_lt _ (by decide)⟩

theorem cancelPacked (p : Parameter) : packed p (negate p) = 0 := by
  apply Fin.ext
  change (p.val+(65536-p.val)%65536)%65536 = 0
  omega

theorem wireZero (every : Bool) (xs : Bytes) : wire every 0 xs = xs := by
  rw [wire,refines,show displacement 0 = 0 by rfl,identity]

theorem undoes (every : Bool) (p q : Parameter) (xs : Bytes) :
    wire every q (wire every p xs) = xs ↔
    (displacement p+displacement q)%period every xs = 0 := by
  rw [twice]
  have h := whole every xs (displacement p + displacement q) 0
  rw [identity,Nat.zero_mod] at h
  exact h

theorem largePair (p q : Parameter) :
    (displacement p+displacement q)%2097152 = 0 ↔ p.val ≠ 32768 ∧ q = negate p := by
  rw [Fin.ext_iff]
  change _ ↔ _ ∧ q.val = (65536-p.val)%65536
  unfold displacement
  split <;> split <;> omega

theorem inverse (every : Bool) (p : Parameter) (xs : Bytes) :
    wire every (negate p) (wire every p xs) = xs ↔
      period every xs ≠ 2097152 ∨ p.val ≠ 32768 := by
  rcases (sizes (options (pivot every xs))).2.2 with small|big
  · have hi := Nat.le_of_dvd (by decide : 0 < 65536) small
    change period every xs ≤ 65536 at hi
    rw [fold16 small,cancelPacked,wireZero]
    exact iff_of_true rfl (.inl (by omega))
  · change period every xs = _ at big
    rw [undoes,big,largePair]
    simp

theorem existence (every : Bool) (p : Parameter) (xs : Bytes) :
    (∃ q, wire every q (wire every p xs) = xs) ↔
      period every xs ≠ 2097152 ∨ p.val ≠ 32768 := by
  constructor
  · rintro ⟨q,ok⟩
    by_cases large : period every xs = 2097152
    · rw [undoes,large,largePair] at ok
      exact .inr ok.1
    · exact .inl large
  · exact fun h => ⟨_,(inverse ..).mpr h⟩

end RCompress.Brotli.Scalars
