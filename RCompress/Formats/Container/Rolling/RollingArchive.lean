import RCompress.Formats.Container.Rolling.ScheduledMachine

import RCompress.Formats.Container.PacketExecution

namespace RCompress.Container.Rolling
open RCompress.Brotli RCompress.Brotli.Growth
open RCompress.LZ.Reservation.Scheduled RCompress.Wire
open Container.Stream

def step (strategy : Strategy) (p : Policy) (s : Standard) (a : Status) (x : Located) :=
  advanceItem strategy p s a.1 a.2 x.offset x.chunk.value

def deliver (a : Status) : Option (Archive × Nat) :=
  if Rolling.stopped a.1.running && Repeats.ready a.1.collected then
    some (⟨a.1.collected.bank.resources.reverse,a.1.collected.notes.reverse⟩,a.2)
  else none

def reader (strategy : Strategy) (p : Policy) (s : Standard) (k : Nat) :
    Sink Status (Archive × Nat) where
  beginFrame _ := some ({},k)
  push := step strategy p s
  close _ := deliver

variable {x : Status} {y : Extraction.State}

theorem endEq (ok : Matches x y) : deliver x = Extraction.deliver y := by
  simp only [deliver,Extraction.deliver,Container.Machine.exported,Container.Machine.finished,
    sameStop ok.2.2,ok.1,ok.2.1]
  rfl

theorem folded (ok : Matches x y) (strategy : Strategy) (p : Policy) (s : Standard)
    (cs : List Located) :
    Option.Rel Matches (cs.foldlM (step strategy p s) x)
      (cs.foldlM (Extraction.step p s) y) := by
  induction cs generalizing x y with
  | nil => exact .some ok
  | cons z zs ih =>
    rw [List.foldlM_cons,List.foldlM_cons,Option.bind_eq_bind,Option.bind_eq_bind]
    apply both (transitionEq ok strategy p s z.offset z.chunk.value)
    exact fun _ _ pair _ => ih pair

theorem process (strategy : Strategy) (p : Policy) (s : Standard) (k : Nat) (f : Frame) :
    (reader strategy p s k).process f = (Extraction.reader p s k).process f := by
  have start : Matches ({},k) ({},k) := ⟨rfl,rfl,.none⟩
  have rel := folded start strategy p s f.entries
  change (f.entries.foldlM (step strategy p s) ({},k)).bind deliver =
    (f.entries.foldlM (Extraction.step p s) ({},k)).bind Extraction.deliver
  generalize f.entries.foldlM (step strategy p s) ({},k) = a at rel ⊢
  generalize f.entries.foldlM (Extraction.step p s) ({},k) = b at rel ⊢
  cases rel with
  | none => rfl
  | some ok => exact endEq ok

end RCompress.Container.Rolling
