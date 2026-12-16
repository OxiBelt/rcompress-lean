import RCompress.Formats.Zstd.Reverse.PriceNormal
import RCompress.Formats.Zstd.Reverse.DeferredKey

namespace RCompress.Zstd.Backward.Deferred.Reduce

structure Form where
  a : Nat
  b : Nat
  c : Nat
  x : Bool
  y : Bool
  terminal : Bool
  deriving Inhabited, BEq, DecidableEq, Repr

def project (p : Pattern) : Form :=
  let s := p.fields
  ⟨s.a,s.b,s.c,s.x,s.y,s.last⟩

def Form.restore (s : Form) : Pattern :=
  (Fields.mk s.a s.b s.c s.x s.y true s.terminal false).restore

def Form.Fits (d : Nat) (s : Form) := s.a ≤ d ∧ s.b ≤ d ∧ s.c ≤ d

variable {a b : Pattern} {d : Nat}

theorem restore (can : Canonical a) (ok : a.Fits d) : (project a).restore = a := by
  have eq := Pattern.round ok
  cases a with
  | nil => rfl
  | one x _ _ =>
    have lo : x ≠ 0 := by simp [Pattern.Fits,Pattern.targets] at ok;omega
    simp [project,Form.restore,Fields.restore,Pattern.fields,lo]
  | two x y _ _ _ =>
    have ⟨lx,ly⟩ : x ≠ 0 ∧ y ≠ 0 := by simp [Pattern.Fits,Pattern.targets] at ok;omega
    simp [project,Form.restore,Fields.restore,Pattern.fields,lx,ly]
  | three a b c x y z t f =>
    obtain ⟨rfl,rfl,_⟩ := can
    exact eq

theorem room (ok : a.Fits d) : (project a).Fits d := Pattern.bounds ok

theorem within (valid : a.Valid) (ok : a.Fits d) : (reduce a).1.Fits d :=
  fun _ hit => ok _ ((reduced valid).subset hit)

theorem equal (va : Canonical a) (vb : Canonical b) (fa : a.Fits d) (fb : b.Fits d) :
    project a = project b ↔ a = b := by
  constructor
  · intro eq
    exact (restore va fa).symm.trans ((congrArg Form.restore eq).trans (restore vb fb))
  · intro eq;rw [eq]

end RCompress.Zstd.Backward.Deferred.Reduce
