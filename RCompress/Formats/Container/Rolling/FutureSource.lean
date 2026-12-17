import RCompress.Formats.Container.Rolling.SourceOrigin

namespace RCompress.Container.Rolling
open RCompress.Brotli RCompress.Brotli.Growth
open RCompress.LZ.Reservation.Scheduled RCompress.Wire
open RCompress.Brotli.Rolling

/-- The ring drops everything at end of stream. Elsewhere its used
    suffix is the smaller of the effective window and output so far. -/
def after (u : State) :=
  match u with
  | .done b _ => b.size
  | u => u.stored.size-u.window

variable {q : Settings} {c : LZ.Reservation.Buffer.Control} {u : State}
    {s : Resume.Stage} {sent : Bytes} {w : Nat} {h : History} {b : Bank}

theorem source (ok : Mirrors q sent c u s) :
    ∃ cap, u.stored.tape.Holds cap s.buffer.toList := by
  cases ok with
  | start => exact ⟨0,⟨[],LZ.Ring.initial 0,rfl⟩⟩
  | head good | payload good | body good => exact ⟨_,good.staged.tape⟩
  | done complete =>
    cases complete with
    | live good => exact ⟨_,good.staged.tape⟩
    | free =>
      rename_i past
      refine ⟨0,past.bytes.toList,⟨rfl,Nat.zero_lt_one,by simp [State.stored,retired,
        LZ.Ring.create],?_⟩,by simp [State.stored,retired,Resume.Stage.buffer]⟩
      intro d pos bound
      exact False.elim (Nat.not_le_of_gt pos bound)

theorem later (good : Aligned q c w sent b h) (paid : b.size ≤ q.limit) :
    b.delivered-b.tape.base.used ≤ b.size-w ∧
    (Growth.flush c b).2.delivered-(Growth.flush c b).2.tape.base.used = b.size-w := by
  have room := good.room
  rw [← good.size,LZ.Tape.available] at room
  rw [(good.flush paid).used,(good.flush paid).delivered,List.length_append,
    Array.length_toList (xs := b.tape.out),Bank.size,good.delivered]
  rw [Bank.size,good.delivered] at room
  omega

theorem boundary (ok : Mirrors q sent c u s) (paid : u.stored.size ≤ q.limit) :
    origin u ≤ after u ∧ origin (Growth.deliver c u).2 = after u := by
  cases ok with
  | start => exact ⟨Nat.le_refl _,rfl⟩
  | head good | payload good | body good => exact later good paid
  | done =>
    refine ⟨?_,rfl⟩
    simp only [origin,State.stored,after,Bank.size]
    omega

theorem windowEq (f : Flow q) : origin (Trim.drain f).state = after f.state := by
  obtain ⟨_,_,ok⟩ := f.live.2
  rw [Trim.drainEq]
  exact (boundary ok f.live.1).2

theorem accessible (f : Flow q) : origin f.state ≤ after f.state := by
  obtain ⟨_,_,ok⟩ := f.live.2
  exact (boundary ok f.live.1).1

end RCompress.Container.Rolling
