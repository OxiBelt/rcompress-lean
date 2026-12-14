import RCompress.Core.Packing

namespace RCompress.Wire.PhaseMap

def up (n : Nat) := 8*((n+7)/8)
def octets (n : Nat) := (n+7)/8

/-- A bit-offset transformer. A cut remembers only the residue at
    the first forced alignment and one nonnegative bit count. -/
inductive Effect where
  | linear (n : Nat)
  | cut (r : Fin 8) (z : Nat)
  deriving Repr, BEq, DecidableEq

def Effect.eval : Effect → Nat → Nat
  | .linear n, p => p+n
  | .cut r z, p => up (p+r.val)+z

def alignAt (a z : Nat) : Effect := .cut ⟨a%8,Nat.mod_lt _ (by decide)⟩ (8*(a/8)+z)

theorem align_eval (a z p : Nat) :
    (alignAt a z).eval p = p+a+padding (p+a)+z := by
  simp only [alignAt,Effect.eval,up,padding];omega

def thenDo : Effect → Effect → Effect
  | .linear a,.linear b => .linear (a+b)
  | .linear a,.cut s b => alignAt (a+s.val) b
  | .cut r a,.linear b => .cut r (a+b)
  | .cut r a,.cut s b => .cut r (up (a+s.val)+b)

theorem compose (x y : Effect) (p : Nat) :
    (thenDo x y).eval p = y.eval (x.eval p) := by
  cases x <;> cases y <;> simp only [thenDo,alignAt,Effect.eval,up] <;> omega

theorem unique {x y : Effect} (eq : ∀ p < 8, x.eval p = y.eval p) : x = y := by
  have a := eq 0 (by decide)
  have b := eq 1 (by decide)
  cases x <;> cases y <;> simp only [Effect.eval,up] at a b
  · congr 1;omega
  · omega
  · omega
  next r t s u =>
    have f := eq ((8-r.val)%8) (Nat.mod_lt _ (by decide))
    have g := eq ((8-s.val)%8) (Nat.mod_lt _ (by decide))
    simp only [Effect.eval,up] at f g
    congr 1
    · apply Fin.ext;omega
    · omega

theorem assoc (x y z : Effect) : thenDo (thenDo x y) z = thenDo x (thenDo y z) := by
  apply unique
  intro p _
  simp only [compose]

end RCompress.Wire.PhaseMap
