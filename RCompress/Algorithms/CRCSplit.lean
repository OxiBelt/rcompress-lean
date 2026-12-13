import RCompress.Algorithms.CRCProjection

namespace RCompress.CRC.Project

def entry (r i x : Nat) := slice r (unticks (8*(i+1)) (inject x))

def gather (read : Nat → Nat → Word) : Nat → Word → Word
  | 0, _ => 0#32
  | d+1, s => gather read d (s <<< 8) ^^^ read d (head s)

theorem peel (x : Word) :
    unticks 8 x = (x <<< 8) ^^^ unticks 8 (inject (head x)) := by
  rw [← reverse_eq,reverseByte]
  simp only [backwards,List.getElem?_toArray,List.getElem?_map,head,inject,
    List.getElem?_range (show (x >>> 24).toNat < 256 from head_lt _),Option.map_some,
    Option.getD_some]

theorem decomposition (d r : Nat) (s : Word) :
    slice r (unticks (8*d) s) =
      slice r (s <<< (8*d)) ^^^ gather (entry r) d s := by
  induction d generalizing s with
  | zero => simp [gather,unticks]
  | succ d ih =>
    rw [Nat.mul_succ,undo_add,peel,backward_linear,slice_linear,ih,gather,
      BitVec.xor_assoc,← BitVec.shiftLeft_add,Nat.add_comm 8 (8*d)]
    rw [entry,Nat.mul_succ,undo_add]

theorem separated {d r : Nat} (le : r ≤ d) (p s : Word) :
    interior d r p s = (p >>> (8*r)) ^^^ gather (entry r) d s := by
  rw [project,decomposition,drops le,BitVec.zero_xor]

theorem refines {d r : Nat} {read : Nat → Nat → Word}
    (ok : ∀ i < d, ∀ x < 256, read i x = entry r i x) (s : Word) :
    gather read d s = gather (entry r) d s := by
  induction d generalizing s with
  | zero => rfl
  | succ d ih =>
    rw [gather,gather,ok _ (Nat.lt_succ_self _) _ (head_lt _),
      ih (fun i h => ok i (by omega))]

/-- At d = 4 all four probes depend only on the initial word. -/
theorem four (read : Nat → Nat → Word) (s : Word) :
    gather read 4 s = (read 0 (head (s <<< 24)) ^^^ read 1 (head (s <<< 16))) ^^^
      (read 2 (head (s <<< 8)) ^^^ read 3 (head s)) := by
  simp only [gather,BitVec.zero_xor,BitVec.xor_assoc,← BitVec.shiftLeft_add,Nat.reduceAdd]

end RCompress.CRC.Project
