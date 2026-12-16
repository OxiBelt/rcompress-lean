import RCompress.Algorithms.Waves.ProbeRankStep

namespace RCompress.LZ.Wave.Joint.Probe.Normal.DP
variable {n : Nat}

def recursive : Nat → List (Key n) → List (Input n) → List (Entry n)
  | 0,_,_ => origin n
  | d+1,rem,xs =>
    merge xs.length rem (fun j => recursive d (rem.erase j) (miss j xs))

theorem exact (rem : List (Key n)) (xs : List (Input n)) {d : Nat}
    (len : rem.length = d) : Solved xs rem (recursive d rem xs) := by
  induction d generalizing rem xs with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp len
    exact base xs
  | succ d ih =>
    rw [recursive]
    refine step (by intro eq;simp [eq] at len) ?_
    intro j mem
    exact ih _ _ (by rw [List.length_erase_of_mem mem,len];omega)

theorem bounded (xs : List (Input n)) (order : List (Key n)) :
    (profile xs order).1 ≤ order.length ∧
    (profile xs order).2 ≤ xs.length*order.length := by
  induction xs with
  | nil => simp [nil_profile]
  | cons x xs ih =>
    rw [add,List.length_cons,Nat.succ_mul]
    have head := bound x order
    exact ⟨Nat.max_le.mpr ⟨head,ih.1⟩,by dsimp only;omega⟩

theorem cap {rem : List (Key n)} {xs : List (Input n)} {zs : List (Entry n)}
    (ok : Solved xs rem zs) : zs.length ≤ rem.length+1 := by
  have unique : (zs.map (fun z => z.value.1)).Nodup := by
    apply List.pairwise_map.mpr
    apply List.Pairwise.imp _ ok.separate
    intro u v apart eq
    rcases Nat.le_total u.value.2 v.value.2 with lo|lo
    · exact apart.1 ⟨Nat.le_of_eq eq,lo⟩
    · exact apart.2 ⟨Nat.le_of_eq eq.symm,lo⟩
  have sub : zs.map (fun z => z.value.1) ⊆ List.range (rem.length+1) := by
    intro i hit
    obtain ⟨z,mem,rfl⟩ := List.mem_map.mp hit
    have ⟨perm,val⟩ := ok.valid z mem
    rw [List.mem_range,val,← perm.length_eq]
    exact Nat.lt_succ_of_le (bounded xs z.order).1
  have := List.Nodup.length_le_of_subset unique sub
  simpa using this

end RCompress.LZ.Wave.Joint.Probe.Normal.DP
