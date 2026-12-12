import RCompress.Algorithms.IntervalSolver
import RCompress.Formats.Deflate.Shortest

namespace RCompress.Deflate.Shortest
open LZ Bellman Wire

def width (n : Nat) := symbolWidth (lengthSymbol n) + (Band.selected lengths n).width

def widths := ((List.range 259).map width).toArray

def lengthCost (n : Nat) := widths[n]?.getD 0

def distanceCost (d : Nat) := 5 + ((d-1).log2-1)

theorem length_exact {n : Nat} (cap : n ≤ 258) : lengthCost n = width n := by
  rw [lengthCost,widths,List.getElem?_toArray,List.getElem?_map,List.getElem?_range (by omega)]
  rfl

theorem distance_exact {d : Nat} (lo : 0 < d) (hi : d ≤ 32768) :
    distanceCost d = 5 + (Band.selected offsets d).width := by
  have h := congrArg Arithmetic.Code.width (Arithmetic.distance_eq lo hi)
  exact congrArg (5 + ·) h

def separate : Separate limits fixedPrice where
  lengthCost := lengthCost
  distanceCost := distanceCost
  agrees := by
    intro d n lo r
    have cap : n ≤ 258 := r.2.2.2
    have high : d ≤ 32768 := r.1
    rw [length_exact cap,distance_exact lo high,width,fixedPrice,Nat.add_assoc
      (symbolWidth _ + (Band.selected lengths n).width)]

def fast (h xs : Bytes) (slots depth : Nat) : SolverFor h xs slots depth :=
  intervals (graph h xs slots depth) fixedPrice (Graph.order limits _ slots depth)
    fixed_ordered separate

def compress (slots depth : Nat) (xs : Bytes) := write (fast [] xs slots depth)

theorem fast_roundtrip (slots depth : Nat) {xs : Bytes} {k : Nat} (le : xs.length ≤ k) :
    inflate k (compress slots depth xs) = some xs :=
  inflate_iff.mpr ⟨le,stream (fast [] xs slots depth) _⟩

theorem same_size (slots depth : Nat) (xs : Bytes) :
    (compress slots depth xs).length = (encode slots depth xs).length := by
  rw [compress,encode,write_size,write_size,total,total,tokens,tokens]
  rw [agree _ (reference [] xs slots depth) (possible ..)]

theorem monotone_depth {small big : Nat} (slots : Nat) (xs : Bytes) (order : small ≤ big) :
    (compress slots big xs).length ≤ (compress slots small xs).length := by
  rw [compress,compress,write_size,write_size]
  have := more_depth (fast [] xs slots small) (fast [] xs slots big) order
  omega

theorem no_worse (slots depth : Nat) (xs : Bytes) :
    (compress slots depth xs).length ≤ (Packed.indexed slots depth [] xs).length := by
  have le := beats_greedy (fast [] xs slots depth)
  rw [compress,write_size,Packed.indexed,Packed.equal _ (fixed_ready (Graph.encode_spec ..)),
    serialized_size]
  omega

theorem prices (slots depth : Nat) (h xs : Bytes) (i : Nat) :
    ((graph h xs slots depth).spans i |>.flatMap Span.tokens).length ≤ 256 := by
  have upper := Graph.one_per_length (Graph.order limits (h ++ xs).toArray slots depth) i
  unfold graph
  exact Nat.le_trans upper (by simp [cap,minimum,Graph.indexed,limits];omega)

end RCompress.Deflate.Shortest
