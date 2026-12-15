import RCompress.Cost.RepeatTradeBounds
import RCompress.Cost.LineMinimum

namespace RCompress.Deflate.Describe.Number

/-- Add direct commands and one chosen repeat kind to a fixed base.
    The mode flag selects variable 17 when true and variable 16 otherwise. -/
structure Lane where
  base : Counts
  use17 : Bool
  deriving Repr, BEq, DecidableEq

def Lane.join (l : Lane) (z : Line.Pick) : Counts :=
  ⟨l.base.d + z.singles,l.base.r + if l.use17 then 0 else z.repeats,
    l.base.s + if l.use17 then z.repeats else 0,l.base.t⟩

def fullFee (a k : Nat) := if a = 0 then 0 else a+k

def Lane.row (l : Lane) (p : Prices) (w n : Nat) : Line.Row :=
  ⟨n-l.base.most,n-l.base.least,if l.use17 then 10 else 6,p w,
    if l.use17 then fullFee (p 17) 3 else fullFee (p 16) 2⟩

def Lane.solve (l : Lane) (p : Prices) (w n : Nat) :=
  l.join (Line.formula (l.row p w n))

def Start (l : Lane) (w : Nat) (seed : Bool) (n : Nat) :=
  (l.use17 = true → w = 0) ∧ (seed = true ∨ n = 0 ∨ 0 < l.base.d+l.base.s+l.base.t)

variable {p : Prices} {w n : Nat} {seed : Bool} {z z' : Line.Pick} {l : Lane}

theorem wide (l : Lane) (p : Prices) (w n : Nat) : 3 ≤ (l.row p w n).span := by
  simp only [Lane.row];split <;> decide

theorem ordered (l : Lane) (p : Prices) (w n : Nat) :
    (l.row p w n).need ≤ (l.row p w n).room := by
  simp only [Lane.row,Counts.least,Counts.most];omega

theorem enabled (a k : Nat) : 0 < fullFee a k ↔ 0 < a := by
  unfold fullFee;split <;> omega

theorem extract (ok : Legal p w seed n (l.join z)) : Line.Fits (l.row p w n) z := by
  cases l with
  | mk base flag =>
    cases flag <;> simp only [Line.Fits,Lane.row,Lane.join,Legal,Counts.least,
      Counts.most,enabled,Bool.false_eq_true,↓reduceIte] at ok ⊢ <;> omega

theorem replace (start : Start l w seed n) (ok : Legal p w seed n (l.join z))
    (other : Line.Fits (l.row p w n) z') : Legal p w seed n (l.join z') := by
  cases l with
  | mk base flag =>
    cases flag <;> simp only [Line.Fits,Lane.row,Lane.join,Legal,Counts.least,Counts.most,
      Start,enabled,Bool.false_eq_true,↓reduceIte] at start ok other ⊢ <;> grind

end RCompress.Deflate.Describe.Number
