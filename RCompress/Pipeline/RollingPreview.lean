import RCompress.Pipeline.RollingFast
import RCompress.Formats.Brotli.Resume.Release

namespace RCompress.Brotli.Rolling
open Wire

/-- Ask for additional bytes from a pending raw block or an
    insertion. This is a nondestructive read at a checkpoint. -/
def inspect (pos need : Nat) (u : State) (bs : Bits) : Option Bytes := do
  match u with
  | .payload _ _ _ (.raw n) =>
    if need ≤ n then ((alignedLiteral pos need).run bs).map Prod.fst else none
  | .body e b _ c cats k =>
    let ((q,_),r) ← (Brotli.command c cats.commands).run bs
    if need ≤ q.insert ∧ q.insert ≤ k then
      let (ins,_) ← (literals e.context c cats.literals (b.prior 1) (b.prior 2) [] need).run r
      return ins.bytes
    else none
  | _ => none

def Cursor.preview (c : Cursor) (count : Nat) : Option Bytes := do
  if count ≤ c.out.size then return (c.out.extract 0 count).toList
  else
    let extra ← inspect (8-c.suffix.length%8) (count-c.out.size) c.state c.suffix
    return c.out.toList ++ extra

variable {sent : Bytes} {u : State} {s : Resume.Stage} {c : Cursor} {f : Resume.Cursor}
  {k n : Nat} {xs finalBytes : Bytes}

theorem Rel.inspect (ok : Rel sent u s) (pos n : Nat) (bs : Bits) :
    inspect pos n u bs = Resume.peek pos n s bs := by
  cases ok with
  | @payload _ _ _ _ _ kind _ => cases kind <;> rfl
  | @body _ e _ _ _ _ _ _ h =>
    simp only [inspect,Resume.peek,h.prior 1 (by unfold capacity;omega),
      h.prior 2 (by unfold capacity;omega)]
  | _ => rfl

theorem Rel.bytes (ok : Rel sent u s) : s.buffer.toList = sent++u.pending.toList := by
  cases ok with
  | start => rfl
  | head ok | payload ok | body ok | done ok => exact ok.1.2

theorem Tracks.bytes (ok : Tracks sent c f) :
    f.stage.buffer.toList = sent++c.out.toList := ok.1.bytes

theorem Tracks.preview (ok : Tracks sent c f) (n : Nat) :
    c.preview n = f.release sent.length n := by
  have less : c.out.size + sent.length = f.stage.produced := ok.1.space.2.2
  rw [Cursor.preview,Resume.Cursor.release]
  by_cases fit : n ≤ c.out.size
  · rw [ite_eq_left fit,ite_eq_left (by omega : sent.length+n ≤ f.stage.produced)]
    rw [Resume.Cursor.slice,ok.bytes,List.drop_take,List.drop_left]
    simp [Array.toList_extract,List.extract_eq_take_drop]
  · simp only [fit,show ¬sent.length+n ≤ f.stage.produced by omega,↓reduceIte,ok.2,
      ok.1.inspect,Resume.Cursor.phase,show sent.length+n-f.stage.produced = n-c.out.size by omega,
      Nat.sub_eq_zero_of_le (by omega : sent.length ≤ f.stage.produced),List.drop_zero,
      Resume.Cursor.slice,ok.bytes,List.drop_take,List.drop_left,Option.bind_eq_bind]
    simp [show f.stage.produced - sent.length = c.out.size by omega,List.take_of_length_le
      (by simp : c.out.toList.length ≤ c.out.size)]

theorem Tracks.early (ok : Tracks sent c f) (fit : c.state.demand ≤ k)
    (visible : c.preview n = some xs) {input : Bytes}
    (done : (f.feed k input).finish = some finalBytes) :
    xs.length = n ∧ xs = (finalBytes.drop sent.length).take n := by
  rw [ok.preview] at visible
  have offered := Resume.Cursor.release_iff.mp visible
  exact ⟨offered.length,offered.slice (by rwa [← ok.1.demand]) done⟩

end RCompress.Brotli.Rolling
