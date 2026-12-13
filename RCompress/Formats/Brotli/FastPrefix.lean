import RCompress.Formats.Brotli.SingleReader

namespace RCompress.Brotli.Run.Collapse
open Wire

def runFinish (limit : Nat) (c : Code) : Reader Code :=
  match c with
  | .single s => read limit s
  | .regular a => (finish limit (.regular a)).run

theorem finish_equal (limit : Nat) (c : Code) :
    runFinish limit c = (finish limit c).run := by
  cases c with
  | single s => exact same limit s
  | regular a => rfl

def accelerated (limit : Nat) (c : Code) : Grammar Code where
  accepts := (finish limit c).accepts
  run := runFinish limit c
  correct := by rw [finish_equal];exact (finish limit c).correct

theorem accelerated_eq (limit : Nat) : accelerated limit = finish limit := by
  funext c
  unfold accelerated
  simp only [finish_equal]

def optimized (limit : Nat) : Grammar Code := do
  let mode ← Grammar.field 2
  if mode = 1 then simple limit
  else do
    let c ← lengthCode mode
    accelerated limit c

/-- Explicit executable reference compiled before the simplification
    rule, for differential checks. -/
def baseline (limit : Nat) : Grammar Code := do
  let mode ← Grammar.field 2
  if mode = 1 then simple limit else complex limit mode

theorem reference : baseline = prefixCode := rfl

@[csimp] theorem decoder : prefixCode = optimized := by
  funext limit
  unfold optimized
  rw [accelerated_eq]
  rfl

end RCompress.Brotli.Run.Collapse
