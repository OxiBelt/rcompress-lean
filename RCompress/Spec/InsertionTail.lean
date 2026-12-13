import RCompress.Spec.LiteralStep
import RCompress.Pipeline.BrotliAdvance

namespace RCompress.Brotli.Micro
open Wire

/-- The command tag has already been consumed. remaining counts
    literal symbols only. budget covers the rest of the meta-block
    after these symbols, including any reference. -/
structure Tail where
  env : Environment
  tables : Coding
  last : Bool
  cmd : Command
  cats : Categories
  remaining : Nat
  budget : Nat

def begin (e : Environment) (c : Coding) (last : Bool) (s : Categories) (k : Nat)
    (q : Command) (i : Category) : Tail :=
  ⟨e,c,last,q,{s with commands := i},q.insert,k-q.insert⟩

def Tail.done (t : Tail) (h : History) (a : Category) (x y : UInt8)
    (bs : Bits) : Option (Resume.Stage × Bits) := do
  if t.budget = 0 then
    return (.body t.env h t.last t.tables {t.cats with literals := a} 0,bs)
  else
    let ((v,d),r) ← (reference t.env.context t.tables t.cats.distances h.recent t.cmd
      ⟨a,x,y,[]⟩).run bs
    if 0 < v.length then
      let effect ← Resume.checkCopy t.env h.bytes.size v t.budget
      let next := effect.commit t.env h
      return (.body t.env next t.last t.tables ⟨a,t.cats.commands,d⟩ (t.budget-effect.length),r)
    else none

def Tail.eval (t : Tail) (h : History) (bs : Bits) : Option (Resume.Stage × Bits) := do
  let (ins,r) ← (literals t.env.context t.tables t.cats.literals (h.prior 1) (h.prior 2) []
    t.remaining).run bs
  t.done (h.put ins.bytes) ins.category ins.newest ins.older r

def Tail.read (t : Tail) (h : History) :=
  next t.env.context t.tables t.cats.literals (h.prior 1) (h.prior 2)

def Tail.advance (t : Tail) (cat : Category) :=
  {t with cats := {t.cats with literals := cat},remaining := t.remaining-1}

variable {t : Tail} {h : History} {b : UInt8} {cat : Category} {bs rest : Bits}

theorem split (pos : 0 < t.remaining) :
    t.eval h bs = ((t.read h).run bs).bind fun ((x,a),r) =>
      (t.advance a).eval (h.put [x]) r := by
  have eq : t.remaining = (t.remaining-1)+1 := by omega
  have first := readNext t.env.context t.tables t.cats.literals (h.prior 1) (h.prior 2) []
    (t.remaining-1) bs
  rw [← eq] at first
  rw [Tail.eval,first,Tail.read]
  generalize (next t.env.context t.tables t.cats.literals (h.prior 1) (h.prior 2)).run bs = answer
  cases answer with
  | none => rfl
  | some pair =>
    obtain ⟨⟨x,a⟩,r⟩ := pair
    simp only [Option.bind_eq_bind,Option.bind_some,Tail.eval,Tail.advance,(carry h x).1,(carry h x).2]
    have acc := accumulated t.env.context t.tables a x (h.prior 1) [] [x] (t.remaining-1) r
    rw [List.nil_append] at acc
    rw [acc]
    cases (literals t.env.context t.tables a x (h.prior 1) [] (t.remaining-1)).run r with
    | none => rfl
    | some p => simp [prepend,put_append,Tail.done]

theorem final (zero : t.remaining = 0) :
    t.eval h bs = t.done h t.cats.literals (h.prior 1) (h.prior 2) bs := by
  have unchanged : h.put [] = h := by simp [History.put]
  simp [Tail.eval,zero,literals,Grammar.run_pure,unchanged]

end RCompress.Brotli.Micro
