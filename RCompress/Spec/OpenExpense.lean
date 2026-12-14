import RCompress.Formats.Deflate.MemberSeries
import RCompress.Cost.EarnCover
import RCompress.Algorithms.EarnIndex
import RCompress.Cost.GainFront

namespace RCompress.Deflate.Allocate
open Collect Splice

def Valid (f : Entry) := ∃ x, f.Meaning x
def Inputs (fs : List Entry) := ∀ f ∈ fs, Valid f

/-- Every element in this list must be followed by another source.
    Each individual end is byte aligned. The final unedited operand
    of a complete file will be appended separately. -/
inductive Open (cap : Nat) : List Entry → Bytes → Nat → Prop where
  | done : Open cap [] [] 0
  | step {f : Entry} {fs pad out n} :
    EditBudget.Legal f.segments cap pad → Open cap fs out n →
    Open cap (f::fs) (Align.commit (f.segments++pad) ++ out)
      (EditBudget.actual f.raw f.segments pad + n)

structure Ticket where
  src : Array UInt8
  mark : Patch.Mark
  report : Nat
  short : Nat

def ticket (cap : Nat) (f : Entry) : Ticket :=
  let a := f.raw.toArray
  let m := Patch.scan 0 f.segments
  ⟨a,m,EditBudget.inspect a m cap,EditBudget.minBytes m.bits cap⟩

def Ticket.debit (t : Ticket) := EditBudget.debit t.report
def Ticket.saved (t : Ticket) := EditBudget.saved t.report
def Ticket.start (t : Ticket) := t.short+t.saved

def Ticket.write (t : Ticket) (cap : Nat) (extra : Bool) :=
  Patch.issue t.src t.mark cap (t.debit + (EditBudget.useExtra t.saved extra).toNat)

variable {f : Entry} {cap : Nat}

theorem Valid.located (ok : Valid f) :
    Patch.Located f.raw f.segments (Pad.trailing f.raw f.segments) := by
  obtain ⟨_,_,_,valid,_⟩ := ok
  exact Patch.located valid

theorem measured (c : 0 < cap) (ok : Valid f) :
    let p := Align.endAt 0 f.segments
    let h := Pad.trailing f.raw f.segments
    let t := ticket cap f
    t.debit = EditBudget.needed p cap h ∧ t.saved = EditBudget.gain p cap h ∧
    t.short = EditBudget.minBytes p cap := by
  have prices := (EditBudget.inspect_eq ok.located c).2
  exact ⟨prices.1,prices.2,by simp [ticket,Patch.scan_eq]⟩

theorem domain (c : 0 < cap) (ok : Valid f) :
    (ticket cap f).saved ∈ EditBudget.spectrum := EditBudget.bucket ok.located c

theorem issue (c : 0 < cap) (ok : Valid f) (take : Bool) :
    (ticket cap f).write cap take =
    (EditBudget.choice (Align.endAt 0 f.segments) cap
      (Pad.trailing f.raw f.segments) take).map (Patch.render f.raw.toArray f.segments) := by
  obtain ⟨debit,earn,_⟩ := measured c ok
  rw [Ticket.write,debit,earn]
  exact Patch.issues ok.located _ _

end RCompress.Deflate.Allocate
