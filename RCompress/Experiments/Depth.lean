import RCompress.Cost.IndexedBill
import RCompress.Formats.Deflate.Single

namespace RCompress.Experiments.Depth
open LZ Deflate

def trap : Bytes := [0,0,0,0,1,0,0,0,0,0,0]
def near : List Token := [.lit 0,.copy 1 3,.lit 1,.copy 4 3,.copy 1 3]
def far : List Token := [.lit 0,.copy 1 3,.lit 1,.copy 5 4,.lit 0,.lit 0]

def parse (depth : Nat) := Graph.encode limits 64 depth [] trap

theorem paths : parse 1 = near ∧ parse 8 = far := by decide +kernel

theorem larger :
    fixedBits (parse 1) = 62 ∧ fixedBits (parse 8) = 67 ∧
    (serializeFixed (parse 1)).length = 8 ∧ (serializeFixed (parse 8)).length = 9 := by
  rw [paths.1,paths.2,serialized_size,serialized_size]
  decide +kernel

theorem still_feasible : (Graph.indexed limits trap.toArray 64 8).Route 0 near := by
  have small : (Graph.indexed limits trap.toArray 64 1).Route 0 (parse 1) :=
    Graph.parse_ok (Graph.greedy _ (Graph.order limits trap.toArray 64 1)) _
  rw [paths.1] at small
  exact Graph.monotone_route (g := Graph.indexed limits trap.toArray 64 1)
    (u := 1) (v := 8) (by decide) small

end RCompress.Experiments.Depth
