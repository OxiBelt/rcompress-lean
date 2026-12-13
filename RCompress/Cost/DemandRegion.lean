import RCompress.Cost.DemandDrift

namespace RCompress.LZ.Demand.Chain

def part (b l m j : Nat) :=
  List.range' (b+j*l+l+1-min l (m-j)) (min l (m-j))

def region (b l m : Nat) := (List.range m).flatMap (part b l m)

def volume (l m : Nat) := ((List.range m).map (fun j => min l (m-j))).sum

variable {i b l m j k cap : Nat} {s : Script}

theorem piece :
    i ∈ part b l m j ↔ ∃ k, 0 < k ∧ k ≤ l ∧ l+j < k+m ∧ i = b+j*l+k := by
  rw [part,List.mem_range'_1]
  constructor
  · intro h
    exact ⟨i-(b+j*l),by omega,by omega,by omega,by omega⟩
  · rintro ⟨k,lo,hi,lt,rfl⟩;omega

theorem disjoint (b l m : Nat) : (region b l m).Nodup := by
  rw [region,List.Nodup,List.pairwise_flatMap]
  refine ⟨fun _ _ => List.nodup_range' 1,List.pairwise_lt_range.imp ?_⟩
  intro _ _ lt x h y g
  obtain ⟨_,_,hk,_,rfl⟩ := piece.mp h
  obtain ⟨_,lo,_,_,rfl⟩ := piece.mp g
  exact Nat.ne_of_lt (separated hk lo lt)

theorem region_size (b l m : Nat) : (region b l m).length = volume l m := by
  simp only [region,volume,List.length_flatMap,part,List.length_range']

theorem count (positive : 0 < l) (fit : l+1 ≤ b) (small : cap < l+1)
    (ok : Least cap b (copies (l+1) l m) (last (b+m*l)) s) :
    s.plan.length = volume l m := by
  have left : s.writes ⊆ region b l m := by
    intro i hit
    have upper := ok.minimal _ (fun x mem => by
      rw [last_iff.mp mem];exact edge positive (Nat.le_refl m))
        (closedTail positive fit) i (.inr hit)
    obtain ⟨a,t,x,y,z,w,rfl⟩ := upper.resolve_left (Nat.not_le_of_gt (ok.shape.hi _ hit))
    exact List.mem_flatMap.mpr ⟨a,List.mem_range.mpr z,piece.mpr ⟨t,x,y,w,rfl⟩⟩
  have right : region b l m ⊆ s.writes := by
    intro i hit
    obtain ⟨a,lt,member⟩ := List.mem_flatMap.mp hit
    obtain ⟨t,lo,hi,use,rfl⟩ := piece.mp member
    have must := forced ok.closure small fit (ok.covers _ (last_iff.mpr rfl)) lo hi
      (List.mem_range.mp lt) use
    exact must.resolve_left (fun le => by have := ok.shape.lo _ le;omega)
  have eq := Nat.le_antisymm (ok.shape.once.length_le_of_subset left)
    ((disjoint b l m).length_le_of_subset right)
  simpa only [Script.writes,List.length_map,region_size] using eq

end RCompress.LZ.Demand.Chain
