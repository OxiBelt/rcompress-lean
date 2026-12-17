import RCompress.Formats.Container.Rolling.TapeInterval

namespace RCompress.Container.Rolling
open RCompress.Brotli RCompress.Brotli.Growth
open RCompress.LZ.Reservation.Scheduled RCompress.Wire
open RCompress.Brotli.Rolling

/-- The first byte still accessible in a rolling bank. -/
def origin (u : State) := u.stored.delivered-u.stored.tape.base.used

theorem copyBase (t : LZ.Tape) (d n : Nat) : (t.copy d n).base = t.base := by
  rw [LZ.Tape.switch]
  induction n generalizing t with
  | zero => rfl
  | succ n ih => rw [LZ.Tape.serial,ih];rfl

theorem commitBase (b : Bank) (e : Environment) (fx : Resume.Effect) :
    (b.commit e fx).tape.base = b.tape.base ∧ (b.commit e fx).delivered = b.delivered := by
  cases fx <;> simp [Bank.commit,cross,copyBase,Bank.add,LZ.Tape.append]

theorem closeFirst (e : Environment) (b : Bank) (f : Bool) :
    origin (Brotli.Rolling.close e b f) = b.delivered-b.tape.base.used := by
  cases f <;> rfl

theorem bodyFirst {e : Environment} {b : Bank} {f : Bool} {code : Coding}
    {cats : Categories} {k : Nat} {bs tail : Bits} {u : State}
    (step : Brotli.Rolling.command e b f code cats k bs = some (u,tail)) :
    origin u = b.delivered-b.tape.base.used := by
  rw [Brotli.Rolling.command] at step
  split at step
  · split at step
    · cases step;exact closeFirst ..
    · contradiction
  · obtain ⟨⟨op,r⟩,_,yes⟩ := Option.bind_eq_some_iff.mp step
    dsimp only at yes
    split at yes
    · obtain ⟨fx,_,done⟩ := Option.bind_eq_some_iff.mp yes
      cases done
      simp only [origin,State.stored,(commitBase ..).1,(commitBase ..).2];rfl
    · contradiction

end RCompress.Container.Rolling
