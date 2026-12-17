import RCompress.Formats.Brotli.Segmentation.ShiftCensus

namespace RCompress.Brotli.Segment

namespace Graph

variable {α : Type} {g : Graph α} {start period : Nat}

theorem repeats (cycle : g.layer (start+period) = g.layer start) (k : Nat) :
    g.layer (start+k+period) = g.layer (start+k) := by
  induction k with
  | zero => simpa using cycle
  | succ k ih =>
    rw [Nat.add_succ,Nat.succ_add,layer,ih,layer]

theorem many (cycle : g.layer (start+period) = g.layer start) (i k : Nat) :
    g.layer (start+i+period*k) = g.layer (start+i) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.mul_succ,← Nat.add_assoc,Nat.add_assoc start i,
      repeats cycle (i+period*k),← Nat.add_assoc,ih]

theorem periodic (cycle : g.layer (start+period) = g.layer start) (k : Nat) :
    g.layer (start+k) = g.layer (start+k%period) := by
  have h := many cycle (k%period) (k/period)
  rw [Nat.add_assoc,Nat.mod_add_div] at h
  exact h

theorem bounds (pos : 0 < period) (cycle : g.layer (start+period) = g.layer start)
    (n : Nat) : ∃ k < start+period, g.layer n = g.layer k := by
  by_cases low : n < start
  · exact ⟨n,by omega,rfl⟩
  have h := periodic cycle (n-start)
  rw [Nat.add_sub_of_le (by omega)] at h
  exact ⟨_,by have := Nat.mod_lt (n-start) pos;omega,h⟩

theorem total (pos : 0 < period) (cycle : g.layer (start+period) = g.layer start)
    {radius : Nat} (all : g.through (start+period) = g.through radius)
    {n : Nat} (limit : radius ≤ n) :
    g.through n = g.through radius := by
  apply Nat.eq_of_testBit_eq
  intro c
  apply Bool.eq_iff_iff.mpr
  constructor
  · intro hit
    obtain ⟨k,_,yes⟩ := (through_iff ..).mp hit
    obtain ⟨i,lt,same⟩ := bounds pos cycle k
    rw [← all]
    exact (through_iff ..).mpr ⟨i,Nat.le_of_lt lt,same ▸ yes⟩
  · intro hit
    obtain ⟨k,h,yes⟩ := (through_iff ..).mp hit
    exact (through_iff ..).mpr ⟨k,Nat.le_trans h limit,yes⟩

end Graph

theorem certificate {d radius start : Nat} (pos : 0 < d) (ok : verifies d radius start) :
    (∀ k, states d (start+k) = saturated d (k%d)) ∧
    (∀ n ≥ radius, catalogue d n = algebra d) := by
  simp only [verifies,Bool.and_eq_true,beq_iff_eq,List.all_eq_true,List.mem_range] at ok
  obtain ⟨⟨⟨cycle,all⟩,eq⟩,parts⟩ := ok
  constructor
  · intro k
    rw [states,Graph.periodic cycle,← states,parts _ (Nat.mod_lt _ pos)]
  · intro n high
    rw [catalogue,Graph.total pos cycle all high]
    exact eq

end RCompress.Brotli.Segment
