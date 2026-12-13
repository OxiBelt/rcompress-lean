import RCompress.Experiments.CapWide
import RCompress.Formats.Zstd.FSE.Layout
import RCompress.Spec.OffsetDomain
import RCompress.Formats.Zstd.Section

namespace RCompress.Zstd.FSE.Wide
open Wire

def rareID (b : Nat) := count b + 2

theorem gaps (n k : Nat) :
    let ps : Distribution := List.replicate n 0 ++ [-1]
    tickets ps k = [] ∧ reserves ps k = [k+n] := by
  induction n generalizing k with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    dsimp only
    rw [List.replicate_succ,List.cons_append,tickets_cons,reserves_cons,
      (ih (k+1)).1,(ih (k+1)).2,show k+1+n = k+n.succ by omega]
    exact ⟨rfl,rfl⟩

theorem places (b : Nat) :
    regular (weights b) = List.replicate 31 0 ∧ rare (weights b) = [rareID b] := by
  change tickets (weights b) 0 = _ ∧ reserves (weights b) 0 = _
  rw [weights,tickets_cons,reserves_cons,(gaps (count b+1) 1).1,(gaps (count b+1) 1).2,
    List.append_nil,show 1+(count b+1) = rareID b by unfold rareID;omega]
  exact ⟨rfl,rfl⟩

theorem highID (b : Nat) : rareID b + 1 = (weights b).length := by
  simp [weights,rareID,-List.reduceReplicate]

theorem index {b i s : Nat} (lo : 2 ≤ b) (place : (i,s) ∈ placements 5 (weights b)) :
    Seq.Carries (build 5 (weights b)) i s := by
  have ok : Fits (2^5) (weights b) := (model lo).valid.2.2.2.2.2
  have perm := placement_perm (by decide : 4 ≤ 5) ok
  have small := List.mem_range.mp (perm.mem_iff.mp (List.mem_map.mpr ⟨(i,s),place,rfl⟩))
  have got : (symbols 5 (weights b)).toList[i]? = some s := by
    rw [Array.getElem?_toList,symbols]
    exact scatter_hit (perm.nodup_iff.mpr List.nodup_range) place (by simpa)
  exact ⟨_,built_at (by decide) ok got⟩

theorem slots {b : Nat} (lo : 2 ≤ b) :
    Seq.Carries (build 5 (weights b)) 0 0 ∧ Seq.Carries (build 5 (weights b)) 31 (rareID b) := by
  constructor
  · apply index lo
    rw [placements,(places b).1,(places b).2]
    exact List.mem_append_left _ (by rw [List.length_singleton];decide +kernel)
  · apply index lo
    rw [placements,(places b).2]
    exact List.mem_append_right _ (List.mem_singleton.mpr rfl)

theorem any (n : Nat) :
    ∃ b, 2 ≤ b ∧ n ≤ rareID b ∧ Seq.Carries (build 5 (weights b)) 31 (rareID b) := by
  refine ⟨n+2,by omega,?_,(slots (by omega : 2 ≤ n+2)).2⟩
  unfold rareID count runs;omega

end RCompress.Zstd.FSE.Wide
