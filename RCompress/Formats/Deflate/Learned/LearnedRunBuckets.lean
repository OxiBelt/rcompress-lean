import RCompress.Formats.Deflate.Learned.LearnedRunFront

namespace RCompress.Deflate.Learned
open LZ Wave Wave.Joint

def Bucket (domain : Price → Prop) (m : Nat) (xs : List Price) :=
  xs.Nodup ∧ ∀ p ∈ xs, Project.Minimal domain p ∧ (roundPrice p).1 = m

theorem bucket_bound {domain : Price → Prop} {xs : List Price} {m : Nat}
    (ok : Bucket domain m xs) : xs.length ≤ 8 := by
  let residue := fun p : Price => p.1%8
  have unique : (xs.map residue).Nodup := by
    apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem (p := ok.1) ?_
    intro p q left right diff same
    obtain ⟨⟨hp,bestP⟩,sp⟩ := ok.2 p left
    obtain ⟨⟨hq,bestQ⟩,sq⟩ := ok.2 q right
    have eq : p.1 = q.1 := by
      change p.1%8 = q.1%8 at same
      change (p.1+7)/8 = m at sp
      change (q.1+7)/8 = m at sq
      omega
    rcases Nat.le_total p.2 q.2 with low|high
    · exact diff (bestQ p hp ⟨Nat.le_of_eq eq,low⟩)
    · exact diff (bestP q hq ⟨Nat.le_of_eq eq.symm,high⟩).symm
  have sub : xs.map residue ⊆ List.range 8 := by
    intro i hit
    obtain ⟨p,_,rfl⟩ := List.mem_map.mp hit
    exact List.mem_range.mpr (Nat.mod_lt _ (by decide))
  simpa using unique.length_le_of_subset sub

namespace Run

def points (f : Bool) := (List.range 8).map (price f)

theorem eight (f : Bool) : (points f).length = 8 ∧ Bucket (attainable f) 29 (points f) := by
  refine ⟨by simp [points],?_,?_⟩
  · apply List.pairwise_map.mpr
    refine List.Pairwise.imp_of_mem (p := List.nodup_range) ?_
    intro i j one two diff eq
    have left := List.mem_range.mp one
    have right := List.mem_range.mp two
    have same := congrArg Prod.fst eq
    change 232-i = 232-j at same
    omega
  · intro q hit
    obtain ⟨k,seen,rfl⟩ := List.mem_map.mp hit
    have le := Nat.le_of_lt_succ (List.mem_range.mp seen)
    exact ⟨frontier.mpr ⟨k,le,rfl⟩,aligned (actual f le)⟩

end Run
end RCompress.Deflate.Learned
