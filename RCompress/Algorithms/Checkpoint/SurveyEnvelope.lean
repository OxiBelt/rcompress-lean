import RCompress.Algorithms.Checkpoint.FaultSurvey

namespace RCompress.LZ.Checkpoint
open Credit

variable {p : Limits} {h : Bytes} {ts : List Token} {k : Nat} {s : Credit.Span} {f : Fault}

theorem allowed :
    survey p h.length k ts = .ok s ↔
      s = Credit.bill ts ∧ ∃ x, Expands p h ts x ∧ x.length ≤ k := by
  rw [surveyEq]
  constructor
  · intro eq
    cases hit : feed p (start p h k) ts with
    | error => simp [hit,summary] at eq
    | ok z =>
      obtain ⟨x,last⟩ := z
      obtain ⟨valid,le,_⟩ := feed_iff.mp hit
      rw [hit,summary] at eq
      exact ⟨(Except.ok.inj eq).symm,x,valid,le⟩
  · rintro ⟨rfl,x,valid,le⟩
    rw [feed_iff.mpr ⟨valid,le,rfl⟩];rfl

theorem rejected :
    survey p h.length k ts = .error f ↔ feed p (start p h k) ts = .error f := by
  rw [surveyEq]
  cases feed p (start p h k) ts <;> simp [summary]

def attempts (p : Limits) (n k : Nat) : List Token → Nat
  | [] => 0
  | t::ts =>
    if t.size ≤ k then
      if accepts p n t then 1+attempts p (n+t.size) (k-t.size) ts else 1
    else 1

theorem work (p : Limits) (h : Bytes) (k : Nat) (ts : List Token) :
    attempts p h.length k ts ≤ min ts.length (k+1) ∧
    2*attempts p h.length k ts ≤ LZ.work p (start p h k) ts + 1 := by
  induction ts generalizing h k with
  | nil => simp [attempts]
  | cons t ts ih =>
    rw [attempts,checkToken,LZ.work,List.length_cons]
    by_cases room : t.size ≤ k
    · rw [ite_eq_left room]
      cases step : step? p h t with
      | none => simp [advance,start,Tape.reduced,room,step]
      | some x =>
        have base : advance p (start p h k) t = .ok (x,start p (h++x) (k-t.size)) := by
          simp [advance,start,Tape.reduced,room,step,retain_append]
        have size := (step_iff.mp step).size
        have pos := (step_iff.mp step).positive
        have len : h.length + t.size = (h++x).length := by rw [List.length_append,size]
        rw [base,Option.isSome_some,ite_eq_left rfl,len]
        have previous := ih (h++x) (k-t.size)
        dsimp only
        omega
    · simp [room,advance,start]

end RCompress.LZ.Checkpoint
