import RCompress.Formats.Shared.Search.OmissionShortcut

namespace RCompress.Shared.Search
open Brotli Brotli.Scalars

namespace Length

/-- A complete omission stores just the fixed emitted bytes and
    earliest mixed-radix position, with no index. -/
inductive Page where
  | constant (out : Bytes) (hit : Option Nat)
  | lookup (extent : Nat) (q : Block)

def preparePage (b : Bank) (n : Nat) (j : Job) (policy : Policy) : Page :=
  if j.shape.family.extent n = 0 then
    .constant (j.shape.lead ++ j.shape.trail) (collapsed b.size j.rows)
  else .lookup (j.shape.extent n) (j.prepare b policy)

def Page.ask (q : Page) (extent : Nat) (out : Bytes) :=
  match q with
  | .constant fixed answer => if out = fixed then answer else none
  | .lookup m block => if extent = m then block.query out else none

theorem dimensions {j : Job} {b : Bank} {n id : Nat} {out : Bytes}
    (ok : b.Uniform n) (h : j.accepts b out id) : out.length = j.shape.extent n := by
  obtain ⟨i,lo,p,_,_,rfl,_⟩ := h
  rw [Class.length,ok _ lo]

theorem pageSpec {b : Bank} {n : Nat} (ok : b.Uniform n)
    (j : Job) (policy : Policy) (out : Bytes) :
    Minimum ((preparePage b n j policy).ask out.length out) (j.accepts b out) := by
  rw [preparePage]
  split
  next zero => exact pureAffixes ok zero out
  next =>
    rw [Page.ask]
    split
    · exact j.solved b policy out
    next wrong =>
      intro k
      exact iff_of_false no (fun ⟨_,m,_⟩ => wrong (dimensions ok m))

theorem agree {b : Bank} {n : Nat} (ok : b.Uniform n)
    (j : Job) (policy : Policy) (out : Bytes) :
    (preparePage b n j policy).ask out.length out = (j.prepare b policy).query out :=
  (pageSpec ok j policy out).same (j.solved b policy out)

theorem noAccess {b : Bank} {n : Nat} {j : Job} {policy : Policy} {m : Nat}
    {block : Block} (active : preparePage b n j policy = .lookup m block)
    (out : Bytes) (other : route j.shape out.length ≠ .exact n) :
    (Page.lookup m block).ask out.length out = none := by
  rw [preparePage] at active
  split at active
  · contradiction
  next live =>
    cases active
    rw [Page.ask,ite_eq_right]
    exact fun eq => other ((exactLength ..).mpr ⟨eq.symm,Nat.pos_of_ne_zero live⟩)

end Length

end RCompress.Shared.Search
