import RCompress.Algorithms.Waves.ProbeRemainder

namespace RCompress.LZ.Wave.Joint.Probe.Normal.DP
variable {α : Type} {xs ys : List α}

def subsets : List α → List (List α)
  | [] => [[]]
  | j::js =>
    let old := subsets js
    old ++ old.map (j::·)

theorem member : ys ∈ subsets xs ↔ ys.Sublist xs := by
  induction xs generalizing ys with
  | nil => simp [subsets]
  | cons j js ih =>
    simp only [subsets,List.mem_append,List.mem_map,ih,List.sublist_cons_iff]
    exact or_congr Iff.rfl (exists_congr fun u => by rw [and_comm,eq_comm])

theorem extent (xs : List α) : (subsets xs).length = 2^xs.length := by
  induction xs with
  | nil => rfl
  | cons j js ih => simp [subsets,ih,Nat.pow_succ,Nat.mul_two]

theorem distinct_sets (ok : xs.Nodup) : (subsets xs).Nodup := by
  induction xs with
  | nil => simp [subsets]
  | cons i is ih =>
    obtain ⟨off,unique⟩ := List.nodup_cons.mp ok
    have sub := ih unique
    rw [subsets,List.nodup_append]
    refine ⟨sub,?_,?_⟩
    · apply List.pairwise_map.mpr
      exact List.Pairwise.imp (fun ne eq => ne (List.cons.inj eq).2) sub
    · intro a hit b mem eq
      obtain ⟨c,_,rfl⟩ := List.mem_map.mp mem
      subst a
      exact off ((member.mp hit).subset List.mem_cons_self)

def layer (ss : List (List α)) (d : Nat) := ss.filter fun a => a.length == d

theorem layer_eq {d : Nat} :
    ys ∈ layer (subsets xs) d ↔ ys.Sublist xs ∧ ys.length = d := by
  rw [layer,List.mem_filter,member,beq_iff_eq]

end RCompress.LZ.Wave.Joint.Probe.Normal.DP
