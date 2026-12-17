import RCompress.Formats.Brotli.Snapshots.Order.SubsetOrders

namespace RCompress.Brotli.Snapshots.OrderDP

open RCompress.LZ.Wave.Joint.Probe RCompress.LZ.Wave.Joint.Probe.Normal

theorem keys (n : Nat) : (List.finRange n).map Fin.val = List.range n := by
  apply List.ext_getElem (by simp)
  intro i _ _
  simp

theorem rowMoves (n m : Nat) : (members n m).length = (DP.subset n m).length := by
  rw [members,←keys,List.filter_map,List.length_map,DP.subset,LZ.Wave.Joint.Probe.edges,List.filter_map,List.length_map]
  rfl

def moves (n : Nat) := ((List.range (2^n)).map fun i => (members n i).length).sum

theorem exact (n : Nat) : moves n = n*2^n/2 := by
  rw [←DP.direct_transitions,DP.moves,DP.addresses,moves,List.map_map]
  apply congrArg (List.sum (α := Nat))
  exact List.map_congr_left fun _ _ => rowMoves _ _

theorem lengthBound (n m : Nat) : (members n m).length ≤ n :=
  by simpa [members] using List.length_filter_le m.testBit (List.range n)

theorem completed (n : Nat) (gain : Reward) {i : Nat} (h : i < 2^n) :
    Best gain (members n i) (read (fill n gain (2^n)) i) := by
  rw [entry h];exact solved h

def expanded (n : Nat) (gain : Reward) :=
  let a := fill n gain (2^n)
  ((List.range (2^n)).map fun i => (read a i).rev.length).sum

theorem expandedEq (n : Nat) (gain : Reward) : expanded n gain = n*2^n/2 := by
  rw [expanded,←exact,moves]
  apply congrArg (List.sum (α := Nat))
  exact List.map_congr_left fun i h => (completed n gain (List.mem_range.mp h)).1.length_eq

theorem work (gain : Reward) :
    (fill 15 gain (2^15)).size = 32768 ∧ moves 15 = 245760 ∧
    (fill 16 gain (2^16)).size = 65536 ∧ moves 16 = 524288 := by
  simp only [dimension,exact]
  decide +kernel

end RCompress.Brotli.Snapshots.OrderDP
