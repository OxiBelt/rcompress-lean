import RCompress.Algorithms.Earn

namespace RCompress.Deflate.Splice.EditBudget
open Wire

def index (p cap : Nat) (h : Bits) :=
  if (keep p cap h).isNone then 0 else spectrum.idxOf (gain p cap h)+1

def classify (v : Nat) :=
  if v%8 = 0 then 0 else if v = 2 then 1 else if v%8 = 4 then 2 else 3

/-- Each phase has one word. Use triplets for the three nonzero
    block caps 1, 2 and 3 or higher. -/
def table : Array UInt32 :=
  #[0x1ff,0x36f61ff,0x26fe1bf,0x36f61ff,0x12ff16f,0x36ed1ff,0x3ff24,0x1ff]

def shift (cap v : Nat) := min 27 (9*classify v + 3*(min cap 3 - 1))

theorem shiftBound (cap v : Nat) : shift cap v+3 ≤ 30 := by
  unfold shift;omega

def entry (p cap v : Nat) :=
  let w := (table[p%8]?.getD 0).toNat
  (w/2^(shift cap v))%8

def debit (code : Nat) := if code = 0 then 2 else 1

def saved (code : Nat) := spectrum[code-1]?.getD 0 * (if code = 0 then 0 else 1)

def exactEntry (p cap : Nat) (h : Bits) :=
  let k := entry p cap (value h)
  decide (index p cap h = k ∧ debit k = needed p cap h ∧ saved k = gain p cap h)

theorem verified : (List.range 8).all (fun p =>
    [1,2,3].all fun k => (Pad.patterns p).all (exactEntry p k)) := by decide +kernel

theorem lookup {p cap : Nat} {h : Bits} (live : 0 < cap) (ok : h.length = padding p) :
    let k := entry p cap (value h)
    index p cap h = k ∧ debit k = needed p cap h ∧ saved k = gain p cap h := by
  have small : min cap 3 ∈ [1,2,3] := by simp;omega
  have usable : h ∈ Pad.patterns (p%8) := Pad.full.mpr (by simp [ok,padding])
  have test := List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp verified _ (List.mem_range.mpr (Nat.mod_lt p (by decide : 0 < 8))))
    _ small) h usable
  have same : entry (p%8) (min cap 3) (value h) = entry p cap (value h) :=
    by simp [entry,shift,Nat.min_assoc]
  have identical : keep (p%8) (min cap 3) h = keep p cap h := (Pad.canonical ..).symm
  simp only [exactEntry,decide_eq_true_eq,index,needed,identical,← canonical p cap h,same] at test
  exact test

theorem layout : table.size = 8 ∧ table.all (fun n => n.toNat < 2^27) := by decide +kernel

end RCompress.Deflate.Splice.EditBudget
