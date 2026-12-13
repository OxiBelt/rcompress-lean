import RCompress.Spec.LiteralCredit

namespace RCompress.Brotli.Micro
open Wire

variable {k : Nat} {t : Tail} {h : History} {x : UInt8} {a : Category} {bs r : Bits}

theorem keep (live : 0 < t.remaining)
    (read : (t.read h).run bs = some ((x,a),r)) (k : Nat) (more : Bits) :
    t.outcome k h (bs++more) = (t.advance a).outcome k (h.put [x]) (r++more) := by
  obtain ⟨_,used,rfl⟩ := (Grammar.run_iff ..).mp read
  rw [Tail.outcome,split live,List.append_assoc,Grammar.run_append _ used]
  rfl

theorem wait (live : 0 < t.remaining)
    (read : (t.read h).run bs = none) (k : Nat) :
    t.outcome k h bs = none := by
  rw [Tail.outcome,split live,read];rfl

theorem tag {e : Environment} {c : Coding} {s : Categories} {n : Nat} {q : Command}
    {i : Category} (yes : 0 < q.insert) (fits : q.insert ≤ n)
    (read : (command c s.commands).run bs = some ((q,i),r)) (k : Nat) (f : Bool) (more : Bits) :
    (Resume.pump k (.body e h f c s n) (bs++more)).finish =
      (begin e c f s n q i).outcome k h (r++more) := by
  obtain ⟨_,used,rfl⟩ := (Grammar.run_iff ..).mp read
  rw [List.append_assoc]
  exact began yes fits (Grammar.run_append _ used _) _

def Tail.ref (t : Tail) (h : History) :=
  reference t.env.context t.tables t.cats.distances h.recent t.cmd
    ⟨t.cats.literals,h.prior 1,h.prior 2,[]⟩

theorem ends (done : t.remaining = 0) (zero : t.budget = 0)
    (fit : h.bytes.size ≤ k) (bs : Bits) :
    t.outcome k h bs =
      (Resume.pump k (.body t.env h t.last t.tables t.cats 0) bs).finish := by
  simp [Tail.outcome,final done,Tail.done,zero,Resume.Stage.demand,fit]

theorem ref_step (done : t.remaining = 0) (nz : t.budget ≠ 0) (h : History) (bs : Bits) :
    t.eval h bs = (do
      let ((v,a),r) ← (t.ref h).run bs
      if 0 < v.length then
        let action ← Resume.checkCopy t.env h.bytes.size v t.budget
        return (.body t.env (action.commit t.env h) t.last t.tables
          {t.cats with distances := a} (t.budget-action.length),r)
      else none) := by
  rw [final done,Tail.done,ite_eq_right nz]
  rfl

end RCompress.Brotli.Micro
