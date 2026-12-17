import RCompress.Algorithms.Checkpoint.StreamOutcome

import RCompress.Pipeline.TapeStream

namespace RCompress.LZ.Checkpoint
open Credit

def accepts (p : Limits) (n : Nat) : Token → Bool
  | .lit _ => true
  | .copy d m => decide (Range p d m ∧ 0 < d ∧ d ≤ n)

/-- Input and output lengths are logical. No history contents are needed. -/
def scan (p : Limits) (n k : Nat) (s : Credit.Span) : List Token → Except Fault Credit.Span
  | [] => .ok s
  | t::ts =>
    if t.size ≤ k then
      if accepts p n t then scan p (n+t.size) (k-t.size) (thenDo s (single t)) ts
      else .error .invalid
    else .error .outputLimit

def survey (p : Limits) (n k : Nat) (ts : List Token) := scan p n k Credit.empty ts

def summary (s : Credit.Span) : Except Fault (Bytes × State) → Except Fault Credit.Span
  | .ok _ => .ok s
  | .error f => .error f

theorem checkToken (p : Limits) (h : Bytes) (t : Token) :
    accepts p h.length t = (step? p h t).isSome := by
  cases t with
  | lit => rfl
  | copy d m => rw [accepts,step?];split <;> simp_all

theorem scanEq (p : Limits) (h : Bytes) (k : Nat) (s : Credit.Span) (ts : List Token) :
    scan p h.length k s ts = summary (thenDo s (Credit.bill ts)) (feed p (start p h k) ts) := by
  induction ts generalizing h k s with
  | nil => simp [scan,feed,summary,Credit.bill]
  | cons t ts ih =>
    rw [scan,checkToken,feed]
    by_cases room : t.size ≤ k
    · rw [ite_eq_left room]
      cases step : step? p h t with
      | none => simp [advance,start,Tape.reduced,room,step,chain,summary]
      | some x =>
        have base : advance p (start p h k) t = .ok (x,start p (h++x) (k-t.size)) := by
          simp [advance,start,Tape.reduced,room,step,retain_append]
        have len : h.length + t.size = (h++x).length := by
          rw [List.length_append,(step_iff.mp step).size]
        rw [base,chain,Option.isSome_some,ite_eq_left rfl,len,ih,Credit.assoc,Credit.cons]
        cases feed p (start p (h++x) (k-t.size)) ts with
        | error => rfl
        | ok z => obtain ⟨_,_⟩ := z;rfl
    · simp [room,advance,start,chain,summary]

theorem surveyEq (p : Limits) (h : Bytes) (k : Nat) (ts : List Token) :
    survey p h.length k ts = summary (Credit.bill ts) (feed p (start p h k) ts) := by
  rw [survey,scanEq,Credit.left]

end RCompress.LZ.Checkpoint
