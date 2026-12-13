import RCompress.Pipeline.PackedRefill
import RCompress.Cost.Ahead

namespace RCompress.Wire.Machine.Refill.Problem
variable {σ α : Type}

theorem meter_from (p : Problem σ α) (q : Traffic) (c : Cursor σ) (old rev : List α)
    (amountEq : p.reach q.calls = q.loaded) (inside : q.loaded ≤ p.input.length)
    (hit : p.result q.loaded = .more old c) :
    let r := p.reader.measured p.limit (store c) rev q (p.input.drop q.loaded)
    p.reach r.2.calls = r.2.loaded := by
  rw [measured]
  split
  next => exact amountEq
  next live =>
    let k := amount p.limit c
    let tally := q.step c.pending.length ((p.input.drop q.loaded).take k).length
    have joined : p.front q.loaded = tally.loaded := by
      rw [target hit]
      simp only [tally,Traffic.step,List.length_take,List.length_drop,k];omega
    have reached : p.reach tally.calls = tally.loaded := by
      change p.reach (q.calls+1) = _
      rw [reach,amountEq,joined]
    have cut : p.input.drop tally.loaded = (p.input.drop q.loaded).drop k := by
      rw [← joined,remaining hit]
    have nextInside : tally.loaded ≤ p.input.length := by rw [← joined,front];omega
    have step := next hit
    rw [joined] at step
    have sz : (store c).held.size = c.pending.length := rfl
    dsimp only
    rw [sz,packed_read]
    cases result : p.reader.reference c ((p.input.drop q.loaded).take (room p.limit c.pending.length)) with
    | bad | done => exact reached
    | more out branch =>
      unfold amount at step
      rw [result] at step
      have link := meter_from p tally branch (old++out) (out.reverse++rev) reached nextInside step
      rw [cut] at link
      exact link
termination_by p.input.length - q.loaded
decreasing_by
  rw [← joined,target hit]
  have size := List.length_pos_iff.mpr (by assumption : p.input.drop q.loaded ≠ [])
  rw [List.length_drop] at size
  have inc := room_pos p.limit c.pending.length
  unfold amount
  omega

def measure (p : Problem σ α) :=
  p.reader.measured p.limit (store p.start) [] {} p.input

theorem measured (p : Problem σ α) (safe : p.reader.Fits) (ready : p.reader.Ready p.start) :
    p.measure.1 = p.reader.feed p.start p.input ∧ p.measure.2.peak ≤ 64 ∧
    p.measure.2.calls = p.count ∧ p.measure.2.loaded = p.reach p.count := by
  obtain ⟨eq,le,_⟩ := p.reader.measured_eq safe p.limit p.start [] {} p.input ready (by decide)
  have hit : p.result 0 = .more [] p.start := by simp [result,Machine.empty ready]
  have reached := p.meter_from {} p.start [] [] rfl (Nat.zero_le _) hit
  have countEq : p.measure.2.calls = p.count := congrArg Prod.snd eq
  refine ⟨?_,le,countEq,?_⟩
  · rw [← bulk_eq ready p.limit];exact congrArg Prod.fst eq
  · rw [← countEq];exact reached.symm

end RCompress.Wire.Machine.Refill.Problem
