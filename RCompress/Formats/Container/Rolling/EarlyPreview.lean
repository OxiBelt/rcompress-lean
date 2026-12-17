import RCompress.Formats.Container.Rolling.FutureSource
import RCompress.Pipeline.RollingPreview

namespace RCompress.Container.Rolling
open RCompress.Brotli RCompress.Brotli.Growth
open RCompress.LZ.Reservation.Scheduled RCompress.Wire
open RCompress.Brotli.Rolling

theorem inspectEq {q : Settings} {c : LZ.Reservation.Buffer.Control}
    {sent : Bytes} {u : State} {s : Resume.Stage} (ok : Mirrors q sent c u s) (pos n : Nat) :
    Brotli.Rolling.inspect pos n u = Resume.peek pos n s := by
  funext bits
  cases ok with
  | body valid =>
    simp only [Brotli.Rolling.inspect,Resume.peek,
      valid.prior 1 (by unfold capacity;omega),valid.prior 2 (by unfold capacity;omega)]
  | @payload _ _ _ _ _ _ kind _ => cases kind <;> rfl
  | _ => rfl

variable {q : Settings} {f : Flow q} {r : Resume.Cursor} {sent : Bytes}

/-- Include previously previewed literals in the visibility test, but
    omit them from the returned slice. Even a zero count can need a test. -/
def preview (f : Flow q) (start n : Nat) (ready : Bytes) : Option Bytes := do
  let size := f.state.stored.size
  if start+n ≤ size then return ready
  let extra ← Brotli.Rolling.inspect (8-f.suffix.length%8) (start+n-size) f.state f.suffix
  return ready ++ extra.drop (start-size)

theorem releaseEq (ok : Growth.Tracks sent f r) (start n : Nat) :
    preview f start n (portion r.stage.buffer.toList start (start+n)) = r.release start n := by
  simp only [preview,Resume.Cursor.release,ok.1.size,ok.2,inspectEq ok.1,Resume.Cursor.phase]
  split
  next fit => simp only [Resume.Cursor.slice,portion,Option.pure_def]
  next extra =>
    have le : r.stage.buffer.toList.length ≤ start+n := by
      rw [Array.length_toList,Resume.Stage.size];omega
    rw [portion,List.take_of_length_le le]
    simp only [Resume.Cursor.slice,← r.stage.size,
      List.take_of_length_le (by simp : r.stage.buffer.toList.length ≤ r.stage.buffer.size)]

end RCompress.Container.Rolling
