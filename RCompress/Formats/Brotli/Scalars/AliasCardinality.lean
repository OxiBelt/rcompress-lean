import RCompress.Formats.Brotli.Scalars.LegalParameters

namespace RCompress.Brotli.Scalars

structure Span where
  start : Nat
  step : Nat
  count : Nat
  deriving DecidableEq, Repr, BEq

def Span.values (s : Span) := List.range' s.start s.count s.step
def interval (m d : Nat) : Span := ⟨d%65536,stride m,65536/stride m⟩

theorem valuesSize (s : Span) : s.values.length = s.count := List.length_range'

theorem ordered {m : Nat} (ok : Supported m) (d : Nat) :
    (interval m d).values.Pairwise (· < ·) ∧ (interval m d).values.Nodup :=
  ⟨List.pairwise_lt_range' _ (sizes ok).1,List.nodup_range' _ (sizes ok).1⟩

theorem indices {m d i : Nat} (ok : Supported m) (low : d < m) :
    i ∈ (interval m d).values ↔ i < 65536 ∧ i%stride m = d%65536 := by
  have pos := (sizes ok).1
  have exact := Nat.mul_div_cancel' (sizes ok).2.1
  have start := start_lt low
  rw [Span.values,interval,List.mem_range']
  dsimp only
  constructor
  · rintro ⟨k,lt,rfl⟩
    have eq := Nat.mul_le_mul_left (stride m) lt
    rw [Nat.mul_succ,exact] at eq
    refine ⟨by omega,?_⟩
    rw [Nat.add_comm,Nat.mul_add_mod,Nat.mod_eq_of_lt start]
  · rintro ⟨le,eq⟩
    refine ⟨i/stride m,?_,?_⟩
    · rw [Nat.div_lt_iff_lt_mul pos,Nat.mul_comm,exact]
      exact le
    · rw [← eq,Nat.mod_add_div]

theorem allValues {m d : Nat} (ok : Supported m) (low : d < m)
    (allow : Allowed m d) (p : Parameter) :
    p.val ∈ (interval m d).values ↔ displacement p%m = d := by
  rw [indices ok low,parameter ok low,and_iff_right p.isLt,and_iff_right allow]

theorem counts (d : Nat) :
    (interval 1 d).count = 65536 ∧ (interval 128 d).count = 512 ∧
    (interval 2048 d).count = 32 ∧ (interval 65536 d).count = 1 ∧
    (interval 2097152 d).count = 1 := by
  exact ⟨rfl,rfl,rfl,rfl,rfl⟩

end RCompress.Brotli.Scalars
