import RCompress.Spec.LiteralPause
import RCompress.Pipeline.PeriodicEffect

namespace RCompress.Brotli.Micro
open Wire

def Tail.act (t : Tail) (size : Nat) (v : Reference) :=
  if 0 < v.length then Resume.checkCopy t.env size v t.budget else none

def Tail.target (t : Tail) (h : History) (a : Category) (op : Resume.Effect) :=
  Resume.Stage.body t.env (op.commit t.env h) t.last t.tables {t.cats with distances := a}
    (t.budget-op.length)

variable {t : Tail} {h : History} {v : Reference} {x : UInt8} {op : Resume.Effect}
  {a : Category} {bs r : Bits} {size k : Nat}

theorem missing (done : t.remaining = 0) (nz : t.budget ≠ 0)
    (read : (t.ref h).run bs = none) (k : Nat) : t.outcome k h bs = none := by
  rw [Tail.outcome,ref_step done nz,read];rfl

theorem run_ref (done : t.remaining = 0) (nz : t.budget ≠ 0)
    (read : (t.ref h).run bs = some ((v,a),r)) (more : Bits) :
    t.eval h (bs++more) =
      (t.act h.bytes.size v).map (fun op => (t.target h a op,r++more)) := by
  obtain ⟨_,used,rfl⟩ := (Grammar.run_iff ..).mp read
  rw [ref_step done nz,List.append_assoc,Grammar.run_append _ used]
  simp only [Option.bind_eq_bind,Option.bind_some,Tail.act,Tail.target]
  split
  · cases Resume.checkCopy t.env h.bytes.size v t.budget <;> rfl
  · rfl

theorem checked (good : t.act size v = some op) :
    Resume.checkCopy t.env size v t.budget = some op ∧
    Rolling.access t.env size op ∧ Rolling.positive op ∧ op.length ≤ t.budget := by
  unfold Tail.act at good;split at good
  · have prep : Resume.prepare t.env size t.budget ⟨[],some v,{}⟩ = some op := good
    exact ⟨good,Rolling.allowed good,Rolling.nonzero prep,(Resume.check_bounds good).1⟩
  · contradiction

theorem fixed (done : t.remaining = 0) (nz : t.budget ≠ 0)
    (read : (t.ref h).run bs = some ((v,a),r)) (good : t.act h.bytes.size v = some op)
    (safe : h.bytes.size+t.budget ≤ k) (more : Bits) :
    t.outcome k h (bs++more) =
      (Resume.pump k (t.target h a op) (r++more)).finish := by
  have cap : (t.target h a op).demand ≤ k := by
    have small := (checked good).2.2.2
    rw [Tail.target,Resume.Stage.demand,addSize h _ (checked good).1];omega
  simp only [Tail.outcome,run_ref done nz read,good,Option.map_some,Option.bind_eq_bind,
    Option.bind_some,cap,↓reduceIte]

theorem rejected (done : t.remaining = 0) (nz : t.budget ≠ 0)
    (read : (t.ref h).run bs = some ((v,a),r)) (bad : t.act h.bytes.size v = none)
    (k : Nat) (more : Bits) : t.outcome k h (bs++more) = none := by
  rw [Tail.outcome,run_ref done nz read, bad];rfl

end RCompress.Brotli.Micro
