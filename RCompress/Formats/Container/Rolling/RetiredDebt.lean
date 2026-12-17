import RCompress.Formats.Container.Rolling.ArchiveCoverage

namespace RCompress.Container.Rolling
open RCompress.Brotli RCompress.Brotli.Growth
open RCompress.LZ.Reservation.Scheduled RCompress.Wire

def debt : Running → Nat
  | none => 0
  | some a => a.reader.held

def rear : Running → Nat
  | none => 0
  | some a => a.reader.pending.rear.length

def Valid (left : Nat) (x : Running) := ∀ a, x = some a → Fits left a.reader

variable {k : Nat} {x : Running} {p : Policy} {s : Standard} {b : Container.Bank}
    {strategy : Strategy} {pos n : Nat} {kind : Container.Kind} {codec : Codec} {a : Reader}

theorem Valid.empty (ok : Valid k x) (closed : Rolling.stopped x) :
    debt x = 0 ∧ rear x = 0 := by
  cases x with
  | none => exact ⟨rfl,rfl⟩
  | some z =>
    have fit := ok z rfl
    have paid := fit.2.2.2.2.2.2.2 closed
    have digits := paid
    rw [Reader.held] at digits
    exact ⟨paid,show z.reader.pending.rear.length = 0 by omega⟩

theorem fresh (ok : Valid k x) (closed : Rolling.stopped x)
    (strategy : Strategy) (ctx : ContextTables) (src : Sources) (ext : Bool) :
    (start strategy k ctx src ext).held = debt x ∧
      (start strategy k ctx src ext).pending.rear.length = rear x := by
  have eq := ok.empty closed
  exact ⟨eq.1.symm,eq.2.symm⟩

/-- A new compressed stream can never inherit an unpaid queue.
    A continued stream keeps both lists and their accounting. -/
theorem setupDebt (ok : Valid k x) (hit : setup strategy k p s b pos kind x codec = some (a,n)) :
    a.held = debt x ∧ a.pending.rear.length = rear x ∧ codec.count = some n := by
  cases codec with
  | raw => contradiction
  | keep m =>
    obtain ⟨v,before,rest⟩ := Option.bind_eq_some_iff.mp hit
    cases before
    split at rest
    · cases rest;exact ⟨rfl,rfl,rfl⟩
    · contradiction
  | br m =>
    rw [setup] at hit
    split at hit
    next closed =>
      cases hit
      exact ⟨(fresh ok closed ..).1,(fresh ok closed ..).2,rfl⟩
    next => contradiction
  | shared m refs =>
    rw [setup] at hit
    split at hit
    next closed =>
      obtain ⟨d,_,eq⟩ := Option.bind_eq_some_iff.mp hit
      cases eq
      exact ⟨(fresh ok closed ..).1,(fresh ok closed ..).2,rfl⟩
    next => contradiction

end RCompress.Container.Rolling
