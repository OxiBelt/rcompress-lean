import RCompress.Formats.Brotli.AddressBody

namespace RCompress.Brotli.Resize
open Wire

structure Observed where
  output : History
  rest : Bits
  peak : Nat

def Observed.forget (o : Observed) := (o.output,o.rest)

/-- The measured state is not part of the termination or progress
    tests. In particular, a larger summary cannot unlock a silent
    self-loop. -/
def audit (e : Environment) (c : Coding) (s : Categories) (h : History)
    (k : Nat) (bs : Bits) (peak : Nat) : Option Observed :=
  if k = 0 then if s.covered then some ⟨h,bs,peak⟩ else none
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
            audit e c op.categories next (k-(next.bytes.size-before)) r
              (max peak (charge before op))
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

theorem erase (e : Environment) (c : Coding) (s : Categories) (h : History)
    (k : Nat) (bs : Bits) (peak : Nat) :
    (audit e c s h k bs peak).map Observed.forget = run e c s h k bs := by
  unfold run
  induction s,h,k,bs,peak using audit.induct e c <;>
    rw [audit,runWith] <;> simp_all (config := {zetaDelta := true}) [Observed.forget,handoff] <;>
    split <;> grind -ring

end RCompress.Brotli.Resize
