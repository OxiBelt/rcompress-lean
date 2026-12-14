import RCompress.Cost.JoinRange

namespace RCompress.Deflate.Splice.Align

def width (n : Nat) := (3*n+1)*(6*n+1)

def rank (p : Nat) (xs : List Chunk) (q : Quote) :=
  (q.score.bytes+xs.length-basePrice p xs) + (6*xs.length+1)*q.score.blocks

variable {xs : List Chunk} {p : Nat} {x y : Quote}

theorem digit (mem : x ∈ routes xs p) :
    x.score.bytes+xs.length-basePrice p xs < 6*xs.length+1 := by
  have h := near mem
  unfold Close at h;omega

theorem limited (mem : x ∈ routes xs p) : rank p xs x < width xs.length := by
  have range := near mem
  have low := digit mem
  unfold width rank
  apply (Nat.div_lt_iff_lt_mul (by omega : 0 < 6*xs.length+1)).mp
  rw [Nat.add_mul_div_left _ _ (by omega),Nat.div_eq_of_lt low,Nat.zero_add]
  exact Nat.lt_succ_of_le range.2.2.1

theorem collision (a : x ∈ routes xs p) (b : y ∈ routes xs p)
    (same : rank p xs x = rank p xs y) : ¬ Apart x y := by
  have lo := congrArg (· % (6*xs.length+1)) same
  have hi := congrArg (· / (6*xs.length+1)) same
  simp only [rank,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (digit a),
    Nat.mod_eq_of_lt (digit b)] at lo
  simp only [rank,Nat.add_mul_div_left _ _ (by omega : 0 < 6*xs.length+1),
    Nat.div_eq_of_lt (digit a),Nat.div_eq_of_lt (digit b)] at hi
  have := near a
  have := near b
  unfold Apart Metric.le
  unfold Close at *
  omega

theorem capacity (xs : List Chunk) (p : Nat) :
    (routes xs p).length ≤ width xs.length := by
  have usable : (routes xs p).Pairwise Apart :=
    (accurate (xs.map prepare)).apart (residue p)
  have once : ((routes xs p).map (rank p xs)).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    exact usable.imp_of_mem fun l r apart eq => collision l r eq apart
  have sub : (routes xs p).map (rank p xs) ⊆ List.range (width xs.length) := by
    intro i h
    obtain ⟨_,mem,rfl⟩ := List.mem_map.mp h
    exact List.mem_range.mpr (limited mem)
  simpa using once.length_le_of_subset sub

end RCompress.Deflate.Splice.Align
