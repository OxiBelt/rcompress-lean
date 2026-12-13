import RCompress.Spec.InsertionTail

namespace RCompress.Brotli.Micro
open Wire

variable {e : Environment} {c : Coding} {s : Categories} {k : Nat} {h : History}
  {bs rest : Bits} {q : Command} {i : Category}

theorem reference_eq (t : ContextTables) (c : Coding) (s : Category) (r : Recent)
    (q : Command) (ins : Inserted) :
    reference t c s r q ins = reference t c s r q ⟨ins.category,ins.newest,ins.older,[]⟩ := rfl

theorem start (positive : 0 < k) (fits : q.insert ≤ k)
    (openTag : (command c s.commands).run bs = some ((q,i),rest)) (last : Bool) :
    Resume.read (.body e h last c s k) bs =
      (begin e c last s k q i).eval h rest := by
  simp only [Resume.read,Resume.readAt,Resume.readBody,Nat.ne_of_gt positive,↓reduceIte,
    plan,instruction,Grammar.run_bind,openTag,Option.bind_some,
    Nat.not_lt_of_ge fits,Tail.eval,begin]
  cases ins : (literals e.context c s.literals (h.prior 1) (h.prior 2) [] q.insert).run rest with
  | none => rfl
  | some pair =>
    obtain ⟨inserted,r⟩ := pair
    have len : inserted.bytes.length = q.insert := by simpa using literals_count ins
    have behind : (h.put inserted.bytes).bytes.size = h.bytes.size+q.insert := by simp [History.put,len]
    have empty : k-q.insert = 0 ↔ q.insert = k := by omega
    simp only [Option.bind_eq_bind,Option.bind_some,Tail.done,empty,behind]
    split
    next zero =>
      simp [Instruction.sized,handoff,issue,behind,zero,Grammar.run_pure]
    next nz =>
      rw [Grammar.run_bind,reference_eq]
      have same : (h.put inserted.bytes).recent = h.recent := rfl
      rw [same]
      cases step : (reference e.context c s.distances h.recent q
          ⟨inserted.category,inserted.newest,inserted.older,[]⟩).run r with
      | none => rfl
      | some ref =>
        obtain ⟨⟨v,d⟩,ys⟩ := ref
        let op := Instruction.mk inserted.bytes (some v) ⟨inserted.category,i,d⟩
        have condition : op.sized ↔ 0 < v.length := Iff.rfl
        have prep : Resume.prepare e h.bytes.size k op =
            Resume.checkCopy e (h.bytes.size+q.insert) v (k-q.insert) := by
          simp [op,Resume.prepare,len]
        simp only [Grammar.run_pure,Option.bind_some,handoff,← Resume.refine_issue]
        split
        next allow =>
          cases effect : Resume.prepare e h.bytes.size k op with
          | none =>
            rw [← prep,effect,ite_eq_left (condition.mp allow)];rfl
          | some a =>
            have used := Resume.commit_size h effect
            have valid := condition.mp allow
            rw [← prep,effect,ite_eq_left valid]
            simp only [Option.map_some,Option.bind_some,Option.pure_def]
            simp only [op,len] at used
            rw [used,Nat.add_sub_cancel_left,Nat.sub_sub]
        next deny =>
          rw [ite_eq_right (mt condition.mpr deny)]

end RCompress.Brotli.Micro
