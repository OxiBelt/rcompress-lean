import RCompress.Formats.Brotli.Segmentation.StateRectangle

namespace RCompress.Brotli.Segment

namespace Joint

def descents (a : Nat) :=
  ((List.range 4).filter (fun i => digit 4 a ((i+1)%4) < digit 4 a i)).length

def cyclic (a : Nat) : Bool := decide (descents a ≤ 1)

def rotation (d c : Nat) := (List.range d).any (fun i => c == turn d i)

/-- The exceptional set appears when the Ferment map is bijective.
    In that case the Shift outputs must be in cyclic order. -/
def globalMask := interior ||| box cyclic (rotation 3)

def oriented (k a : Nat) :=
  cyclic a && (collision 4 a || a == turn 4 (k%4))

def timed (k : Nat) := interior ||| box (oriented k) (fun b => b == turn 3 (k%3))

set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
set_option exponentiation.threshold 9000 in
theorem orientationCheck :
    cumulative 18 = globalMask ∧
    (∀ i : Fin 12, front (25+i.val) = timed (25+i.val)) ∧
    ((List.range 256).filter cyclic).length = 128 ∧
    ((List.range 256).filter (fun a => cyclic a && collision 4 a)).length = 124 := by
  decide +kernel

end Joint

end RCompress.Brotli.Segment
