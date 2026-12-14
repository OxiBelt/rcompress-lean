import RCompress.Formats.Brotli.AddressBody

namespace RCompress.Brotli.Observe
open Wire Resize

variable {σ : Type}

structure Sample (σ : Type) where
  output : History
  rest : Bits
  state : σ

def update (push : σ → Site → σ) (state : σ) (pos : Nat) (op : Instruction) :=
  match op.reference with
  | none => state
  | some v => push state ⟨pos+op.literals.length,v.distance⟩

theorem event (push : σ → Site → σ) (state : σ) (h : History) (op : Instruction) :
    update push state h.bytes.size op = (sites h op).foldl push state := by
  cases hit : op.reference <;> simp [sites,site,hit,update,History.put]

def Sample.forget (o : Sample σ) := (o.output,o.rest)

/-- The measured state is not part of the termination or progress
    tests. In particular, a larger summary cannot unlock a silent
    self-loop. -/
def audit (push : σ → Site → σ) (e : Environment) (c : Coding) (s : Categories) (h : History)
    (k : Nat) (bs : Bits) (state : σ) : Option (Sample σ) :=
  if k = 0 then if s.covered then some ⟨h,bs,state⟩ else none
  else
    match _parsed : (plan e c s h k).run bs with
    | none => none
    | some (op,r) =>
      if op.sized then
        let step := handoff h.bytes.size (issue e) h k op
        let before := step.1
        match step.2 with
        | none => none
        | some next =>
          if progress before next.bytes.size s op.categories bs r then
            audit push e c op.categories next (k-(next.bytes.size-before)) r
              (update push state before op)
          else none
      else none
termination_by (k + bs.length,s.rank)
decreasing_by
  have short := Grammar.consumed _parsed
  have move := progress_iff.mp (by assumption :
    progress h.bytes.size next.bytes.size s op.categories bs r = true)
  simp only [handoff]
  by_cases size : k - (next.bytes.size - h.bytes.size) + r.length < k + bs.length
  · exact Prod.Lex.left _ _ size
  · have eq : k - (next.bytes.size - h.bytes.size) + r.length = k + bs.length := by omega
    rw [eq]
    exact Prod.Lex.right _ (by omega)

theorem erase (push : σ → Site → σ) (e : Environment) (c : Coding) (s : Categories) (h : History)
    (k : Nat) (bs : Bits) (state : σ) :
    (audit push e c s h k bs state).map Sample.forget = run e c s h k bs := by
  unfold run
  induction s,h,k,bs,state using audit.induct push e c <;>
    rw [audit,runWith] <;> simp_all (config := {zetaDelta := true}) [Sample.forget,handoff] <;>
    split <;> grind -ring

end RCompress.Brotli.Observe
