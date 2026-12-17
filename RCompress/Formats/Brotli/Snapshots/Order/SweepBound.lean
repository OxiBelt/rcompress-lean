import RCompress.Formats.Brotli.Snapshots.Order.SweepMeter

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Tail

namespace Prune

def Meter.Valid (m : Meter) :=
  m.improvements ≤ m.solved ∧ m.solved ≤ m.calls ∧ m.calls ≤ 3*m.solved

theorem addValid {m : Meter} (ok : m.Valid) (a : Proposal) {e : Event}
    (bound : ∀ b, e = .tried b → 1 ≤ b.calls ∧ b.calls ≤ 3) : (m.add a e).Valid := by
  unfold Meter.Valid at *
  cases e with
  | outside | rejected => exact ok
  | tried b =>
    have h := bound b rfl
    simp only [Meter.add]
    split <;> omega

variable (h : Filter) (v : Policy) (n : Nat) (xs : List Nat)

theorem counted (a : State) (u : Nat) (ok : a.cost.Valid) :
    (advance h v n xs a u).cost.Valid := by
  apply addValid ok
  intro b got
  simp only [check] at got
  split at got
  · split at got
    next => contradiction
    next => cases got;exact calls ..
  · contradiction

theorem invariant {a : State} (ok : a.cost.Valid) (us : List Nat) :
    (scan h v n xs a us).cost.Valid := by
  induction us generalizing a with
  | nil => exact ok
  | cons u us ih => exact ih (counted h v n xs a u ok)

theorem limit (us : List Nat) :
    let m := (sweep h v n xs us).cost
    m.improvements ≤ m.solved ∧ m.solved ≤ m.calls ∧
      m.calls ≤ 3*m.solved ∧ m.calls ≤ 3*(relevant xs.length us-m.rejected) := by
  let state : State := { best := plain n xs }
  have valid := invariant h v n xs (a := state) (by simp [state,Meter.Valid]) us
  have hits := (exact h v n xs us).1
  change (sweep h v n xs us).cost.Valid at valid
  unfold Meter.Valid at valid
  unfold Meter.trials at hits
  omega

end Prune

end Tail

end Pages

end RCompress.Brotli.Snapshots.OrderDP
