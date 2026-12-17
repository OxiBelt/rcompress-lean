import RCompress.Formats.Zstd.Catalogue.ValidatedStore

import RCompress.Pipeline.ZstdReportPull

namespace RCompress.Zstd.Catalogue

open Incremental Wire

variable {c : Contract}

def Store.beginFrame (s : Store c) (k : Nat) : Option Header → Report.Result (State × Bytes)
  | none => .ok (⟨k,.frames true⟩,[])
  | some h => do
    if h.window ≤ c.window then
      let d ← s.select h.dictionary
      let z := Session.mk h (SplitReplay.source s.settings h d) d.tracks
        (LZ.Ring.create 0) 0 XXH.start
      return (⟨k,.payload z⟩,[])
    else .error (.window h.window c.window)

theorem Store.beginEq (s : Store c) (k : Nat) :
    s.beginFrame k = Report.start s.settings k := by
  funext h
  cases h with
  | none => rfl
  | some h =>
    rw [Store.beginFrame,Report.start,Store.selectEq]
    rfl

def Store.advance (s : Store c) (v : State) (m : Mode) (z : Phase) (b : UInt8) :=
  match m,z with
  | .frames _,.inl x =>
    Report.deliver v .opening .inl (s.beginFrame v.left) (opening.next x b)
  | _,_ => Report.consume s.settings v m z b

theorem Store.advanceEq (s : Store c) (v : State) (m : Mode) (z : Phase) (b : UInt8) :
    s.advance v m z b = Report.consume s.settings v m z b := by
  cases m <;> cases z <;> first | rfl | rw [Store.advance,Report.consume,Store.beginEq]

def Store.step (s : Store c) (cursor : Report.Cursor) (b : UInt8) : Report.Result (Report.Cursor × Bytes) :=
  match cursor with
  | .fresh v =>
    match (scanner s.settings v.left v.mode).start with
    | .need z => s.advance v v.mode z b
    | _ => .error .opening
  | .pending v z => s.advance v v.mode z b

theorem Store.stepEq (s : Store c) : s.step = Report.step s.settings := by
  funext cur b
  cases cur with
  | pending => exact s.advanceEq ..
  | fresh v =>
    rw [Store.step,Report.step]
    cases (scanner s.settings v.left v.mode).start <;> first | rfl | exact s.advanceEq ..

end RCompress.Zstd.Catalogue
