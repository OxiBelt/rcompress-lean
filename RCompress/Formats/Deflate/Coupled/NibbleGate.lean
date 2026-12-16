import RCompress.Formats.Deflate.Coupled.NibbleDistribution

namespace RCompress.Deflate.Coupled.Nibble.Probe
open Wire

inductive Mode where
  | all | two | biased
  deriving Repr, DecidableEq

def Mode.guess (mode : Mode) (bs : Bytes) :=
  match mode with
  | .all => fixed bs
  | .two => adaptive.read bs
  | .biased => shortcut bs

theorem guess_ok (mode : Mode) (a : Window) (rest : Bytes) :
    mode.guess (lead a ++ rest) = a.val := by
  cases mode
  · exact complete a rest
  · exact identify valid a rest
  · exact shortcut_ok a rest

def gate (mode : Mode) (bs : Bytes) : Option (Window × Bytes) :=
  let k := mode.guess bs
  if hi : k < 242 then
    let a : Window := ⟨k,hi⟩
    let h := Packed.direct a
    if bs.take h.length = h then some (a,bs.drop h.length) else none
  else none

theorem gate_iff {mode : Mode} {a : Window} {bs rest : Bytes} :
    gate mode bs = some (a,rest) ↔ bs = lead a ++ rest := by
  constructor
  · intro hit
    simp only [gate,Packed.fast] at hit
    split at hit
    next hi =>
      split at hit
      next eq =>
        cases hit
        exact (List.take_append_drop _ _).symm.trans (congrArg (· ++ _) eq)
      next => contradiction
    next => contradiction
  · intro eq
    subst bs
    simp [gate,guess_ok,Packed.fast]

theorem prefixFree {a b : Window} {xs ys : Bytes}
    (eq : lead a ++ xs = lead b ++ ys) : a = b ∧ xs = ys := by
  have same := (gate_iff (mode := .two)).mpr eq
  rw [(gate_iff (a := a) (rest := xs) (mode := .two)).mpr rfl] at same
  exact Prod.mk.inj (Option.some.inj same)

end RCompress.Deflate.Coupled.Nibble.Probe
