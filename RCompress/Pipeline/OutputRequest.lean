import RCompress.Pipeline.OutputBundle
import RCompress.Pipeline.DeferredBank
import RCompress.Pipeline.RollingFast

namespace RCompress.Brotli.Rolling
open LZ Resume

structure Request where
  before : Bank
  env : Environment
  last : Bool
  tables : Coding
  cats : Categories
  left : Nat
  effect : Effect

def Request.stable (x : Request) := x.before.emit (capacity x.env)

def Request.bundle (x : Request) :=
  Bundle.mk x.before.tape.out (generate x.env x.stable x.effect)

def Request.immediate (x : Request) :=
  State.body x.env (x.before.commit x.env x.effect) x.last x.tables x.cats x.left

def Request.closed (x : Request) :=
  State.body x.env (x.stable.seal x.env x.effect) x.last x.tables x.cats x.left

structure Request.Valid (sent : Bytes) (x : Request) : Prop where
  room : 2 ≤ x.env.window
  valid : ∃ h, x.before.Valid (capacity x.env) sent h ∧
    access x.env h.bytes.size x.effect ∧ positive x.effect

variable {sent : Bytes} {x : Request} {u : State} {s t : Stage}

theorem Rel.unique (a : Rel sent u s) (b : Rel sent u t) : s = t := by
  cases a <;> cases b
  · rfl
  all_goals
    rename_i x _ y
    have eq := x.recover.symm.trans y.recover
    rw [eq]

theorem Request.Valid.endState (ok : x.Valid sent) (st : Rel sent x.immediate s) :
    Rel (sent++x.bundle.bytes) x.closed s := by
  obtain ⟨h,loaded,room,pos⟩ := ok.valid
  have first : Rel sent x.immediate
      (.body x.env (x.effect.commit x.env h) x.last x.tables x.cats x.left) :=
    .body (loaded.commit room)
  rw [st.unique first]
  have sealed := loaded.emit.seal rfl ok.room room pos
  rw [Request.bundle,Bundle.bytes,← List.append_assoc]
  exact .body sealed

theorem Request.Valid.emission (ok : x.Valid sent) :
    x.bundle.bytes = x.immediate.pending.toList ∧ x.closed.pending = #[] := by
  obtain ⟨h,loaded,room,pos⟩ := ok.valid
  have d := generatedBytes loaded.emit room pos
  have o := generatedBytes loaded room pos
  have eq := List.append_cancel_left (d.1.symm.trans o.1)
  refine ⟨?_,rfl⟩
  simp only [Request.bundle,Bundle.bytes,stable,eq,Request.immediate,State.pending,State.stored,
    loaded.cycle room pos,Bank.add,Tape.out_append]

end RCompress.Brotli.Rolling
