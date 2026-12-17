import RCompress.Algorithms.Reservation.GrowTable

namespace RCompress.LZ.Reservation

namespace Plan

variable {p : Budget} {s : State} {v : Nat} {f : Failure}

theorem success (hit : build p v = .ok s) :
    Good p s ∧ s.rows.size = v+1 := by
  have ok := construction p v
  rw [hit] at ok
  exact ok

theorem failure (bad : build p v = .error f) :
    Blocked p f ∧ f.atSize ≤ v := by
  have ok := construction p v
  rw [bad,Reached] at ok
  exact ⟨ok.1,Nat.le_of_lt_succ ok.2⟩

theorem existsBuild : (∃ s, build p v = .ok s) ↔ ∃ xs, Valid p v xs := by
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨ok,len⟩ := success h
    obtain ⟨xs,best,_⟩ := ok.valid v (by omega)
    exact ⟨_,best.1⟩
  · intro feasible
    cases eq : build p v with
    | ok t => exact ⟨_,rfl⟩
    | error e =>
      have bad := failure eq
      exact False.elim (bad.1.2.2.1 _ bad.2 feasible)

theorem lastCursor (hit : build p v = .ok s) : (row s.rows v).parent = s.cursor := by
  cases v with
  | zero => cases hit;rfl
  | succ v =>
    rw [build,resume] at hit
    cases prev : fill p root v with
    | error f => rw [prev] at hit;contradiction
    | ok u =>
      have len := (success (show build p v = .ok u from prev)).2
      rw [prev] at hit
      change fill p u 1 = _ at hit
      have one : fill p u 1 = step p u := by rw [fill];cases step p u <;> rfl
      rw [one,step] at hit
      split at hit
      next =>
        cases hit
        dsimp only [record]
        rw [← len,finalRow]
      next => contradiction

theorem probeCount (hit : build p v = .ok s) :
    s.probes = v + (row s.rows v).parent ∧ s.probes ≤ 2*v-1 := by
  obtain ⟨ok,len⟩ := success hit
  have exactCount := ok.accounting
  have eq := lastCursor hit
  rcases Nat.eq_zero_or_pos v with zero|pos
  · have := ok.inside
    omega
  · have := (prices ok.valid (i := v) (by omega)).2 pos
    omega

theorem failedCount (bad : build p v = .error f) :
    f.probes = 2*f.atSize-1 ∧ f.probes ≤ 2*v-1 := by
  have ⟨blocked,le⟩ := failure bad
  have := blocked.2.2.2
  omega

end Plan

end RCompress.LZ.Reservation
