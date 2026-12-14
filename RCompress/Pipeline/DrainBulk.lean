import RCompress.Pipeline.WriterFold

namespace RCompress.Wire.Writer

/-- The first chunk consumes the space above the undrainable bits.
    Every subsequent nonterminal chunk is a whole reservoir. -/
def bulk (s : Writer) (xs : Bits) (calls : Nat := 0) : Writer × Nat :=
  if xs.isEmpty then (s,calls) else
    let n := 64-s.phase
    let next := push 64 s (Reservoir.ofBits (xs.take n))
    bulk next (xs.drop n) (calls+1)
termination_by xs.length
decreasing_by
  have : 0 < xs.length := List.length_pos_iff.mpr (by intro e;subst xs;contradiction)
  rw [List.length_drop]
  unfold phase
  omega

def loads (phase n : Nat) := if n = 0 then 0 else (phase+n+63)/64

theorem atPhase {s : Writer} {r : Reservoir} (ok : s.Valid) (fits : r.size+s.phase ≤ 64) :
    (push 64 s r).pending.size ≤ 64 := by
  rw [push];split
  · assumption
  · change s.drain.pending.size + r.size ≤ 64
    rw [(drained ok).2.2.1];omega

theorem costStep {q n : Nat} (small : q < 8) (pos : 0 < n) :
    loads q n = 1 + loads ((q+min n (64-q))%8) (n-(64-q)) := by
  by_cases enough : n ≤ 64-q
  · simp only [loads,show n-(64-q) = 0 by omega,↓reduceIte];split <;> omega
  · rw [Nat.min_eq_right (by omega : 64-q ≤ n)]
    unfold loads
    split <;> split <;> omega

theorem bulk_ok {s : Writer} (ok : Limited 64 s) (xs : Bits) (calls : Nat) :
    Limited 64 (bulk s xs calls).1 ∧ (bulk s xs calls).1.bits = s.bits ++ xs ∧
      (bulk s xs calls).2 = calls + loads s.phase xs.length := by
  rw [bulk]
  split
  next empty =>
    have e : xs = [] := by simpa using empty
    simp [ok,e,loads]
  next ne =>
    have live : 0 < xs.length := List.length_pos_iff.mpr (by intro e;subst xs;contradiction)
    let n := 64-s.phase
    let r := Reservoir.ofBits (xs.take n)
    have valid : r.Valid := Reservoir.ofBits_valid _
    have small : s.phase < 8 := Nat.mod_lt _ (by decide)
    have len : r.size = min xs.length n := by
      change (xs.take n).length = _
      rw [List.length_take,Nat.min_comm]
    have limited : Limited 64 (push 64 s r) :=
      ⟨(push_ok ok.1 valid).1,atPhase ok.1 (by rw [len];unfold n;omega)⟩
    obtain ⟨safe,same,steps⟩ := bulk_ok limited (xs.drop n) (calls+1)
    refine ⟨safe,?_,?_⟩
    · rw [same,(push_ok ok.1 valid).2,show r.bits = xs.take n by simp [r],
        List.append_assoc,List.take_append_drop]
    · rw [steps,push_phase ok.1 valid,len,List.length_drop,Nat.add_assoc calls 1,costStep small live]
termination_by xs.length
decreasing_by
  have : 0 < xs.length := List.length_pos_iff.mpr (by intro e;subst xs;contradiction)
  rw [List.length_drop];unfold phase;omega

end RCompress.Wire.Writer
