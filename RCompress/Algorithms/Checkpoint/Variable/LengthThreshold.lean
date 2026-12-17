import RCompress.Algorithms.Checkpoint.FaultSurvey

namespace RCompress.LZ.Checkpoint.Variable
open Credit

inductive Decision where
  | reject
  | credit (seed : Nat)
  | allow (seed : Nat)
  deriving Repr,BEq,DecidableEq

def Decision.reply (n : Nat) : Decision → Option Fault
  | .reject => some .invalid
  | .credit d => if d ≤ n then some .outputLimit else some .invalid
  | .allow d => if d ≤ n then none else some .invalid

def Decision.prepend (d size : Nat) : Decision → Decision
  | .reject => .reject
  | .credit b => .credit (max d (b-size))
  | .allow b => .allow (max d (b-size))

/-- Classify every possible prior length for a fixed token list and grant. -/
def decideAll (p : Limits) (k : Nat) : List Token → Decision
  | [] => .allow 0
  | t::ts =>
    if t.size ≤ k then
      if accepts p p.window t then
        Decision.prepend (Credit.single t).seed t.size (decideAll p (k-t.size) ts)
      else .reject
    else .credit 0

def response {α : Type} : Except Fault α → Option Fault
  | .ok _ => none
  | .error f => some f

theorem prependEq (d m n : Nat) (q : Decision) :
    (q.prepend d m).reply n =
      if d ≤ n then q.reply (n+m) else some .invalid := by
  cases q <;> simp only [Decision.prepend,Decision.reply]
  all_goals repeat' first | rfl | omega | split

theorem acceptsEq (p : Limits) (n : Nat) (t : Token) :
    accepts p n t ↔ accepts p p.window t ∧ (Credit.single t).seed ≤ n := by
  cases t with
  | lit => simp [accepts,Credit.single]
  | copy => simp [accepts,Credit.single,Range];grind

theorem scanClass (p : Limits) (n k : Nat) (ts : List Token) (s : Credit.Span) :
    (decideAll p k ts).reply n = response (scan p n k s ts) := by
  induction ts generalizing n k s with
  | nil => simp [decideAll,Decision.reply,scan,response]
  | cons t ts ih =>
    rw [decideAll,scan]
    by_cases enough : t.size ≤ k
    · rw [ite_eq_left enough,ite_eq_left enough]
      by_cases valid : accepts p p.window t
      · rw [ite_eq_left valid,prependEq]
        split
        next low =>
          rw [ite_eq_left ((acceptsEq ..).mpr ⟨valid,low⟩)]
          exact ih ..
        next high =>
          rw [ite_eq_right (fun e => high ((acceptsEq ..).mp e).2)]
          rfl
      · rw [ite_eq_right valid,ite_eq_right (fun a => valid ((acceptsEq ..).mp a).1)]
        rfl
    · simp [enough,Decision.reply,response]

theorem firstFault (p : Limits) (h : Bytes) (k : Nat) (ts : List Token) :
    (decideAll p k ts).reply h.length = response (feed p (start p h k) ts) := by
  rw [scanClass _ _ _ _ Credit.empty,← survey,surveyEq]
  cases feed p (start p h k) ts <;> rfl

end RCompress.LZ.Checkpoint.Variable
