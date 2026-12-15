import RCompress.Formats.Container.PlacementTrade
import RCompress.Formats.Container.DirectorySweep

namespace RCompress.Container.Placement.Trade.Examples
open Experiments.Box Builder

def earlier (m : Nat) : List Piece :=
  metadata .metadata [] :: List.replicate (m-1) (data .whole [])

def spanAt (wide : Bool) : List Piece :=
  let m := if wide then 16 else 15
  let n := if wide then 4 else 5
  let initial := earlier m ++ List.replicate (n-(if wide then 2 else 1)) (data .whole [])
  let location := 16384-129
  let withCopy := initial ++ [.padding (location-ptr initial-2),metadata (.repeated false) []]
  if wide then withCopy ++ [.padding (2097152-130-(location+4)-3),data .whole []]
  else withCopy

def position (wide early : Bool) : Split :=
  let j := (if wide then 16 else 15) - (if early then 1 else 0)
  let ps := spanAt wide
  ⟨ps.take j,ps.drop j⟩

def numbers (wide early : Bool) : Nat × Nat × Nat × Nat :=
  let s := position wide early
  let x := solve s.template
  (s.pos,x,s.pos+x,payload (shifted s.template x))

end RCompress.Container.Placement.Trade.Examples

namespace RCompress.Container.Placement.Trade.Examples
open RCompress.Container.Activation

/-- Once the ordinary one-byte offsets have crossed, 127 bytes
    remain in the baseline. Moving one more row charges one byte.
    Both fields naming the repeat cross at 129. -/
def jumps (wide : Bool) : List Nat :=
  if wide then [129,129,130] else [129,129]

def normalized (wide early : Bool) := quote frame (127+early.toNat) (jumps wide)

def optimum (wide early : Bool) :=
  if early then if wide then 133 else 132 else 128

theorem minimum (wide early : Bool) :
    Least (normalized wide early) (optimum wide early) := by
  have sorted : (jumps wide).Pairwise (· ≤ ·) := by cases wide <;> decide
  have exact := Activation.minimum frame_mono (127+early.toNat) sorted
  have span : sweep frame (127+early.toNat) (jumps wide) = optimum wide early := by
    cases wide <;> cases early <;> simp only [jumps,optimum,Bool.false_eq_true,
      Bool.toNat_true,Bool.toNat_false,↓reduceIte,Nat.add_zero]
    · rw [sweep,Activation.Examples.small 127 (by decide)];decide
    · simp [sweep,Activation.Examples.wider 128 (by decide) (by decide),
        Activation.Examples.wider 129 (by decide) (by decide),
        Activation.Examples.wider 130 (by decide) (by decide)]
    · rw [sweep,Activation.Examples.small 127 (by decide)];decide
    · simp [sweep,Activation.Examples.wider 128 (by decide) (by decide),
        Activation.Examples.wider 129 (by decide) (by decide),
        Activation.Examples.wider 130 (by decide) (by decide),
        Activation.Examples.wider 131 (by decide) (by decide)]
  rw [span] at exact
  exact exact

theorem cascade :
    60 + optimum false true = 64 + optimum false false ∧
    64 + optimum true true > 68 + optimum true false := by decide

end RCompress.Container.Placement.Trade.Examples
