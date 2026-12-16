import RCompress.Formats.Deflate.Learned.SkylineFilter

namespace RCompress.Deflate.Learned.Skyline
open LZ Wave RCompress.Deflate.Dynamic
variable {b : Books} {w x y : Nat} {ds : List Nat}

theorem unique_key (ok : Sorted b w ds) (left : x ∈ ds) (right : y ∈ ds)
    (same : key b w x = key b w y) : x = y := by
  induction ds with
  | nil => contradiction
  | cons a rest ih =>
    obtain ⟨present,order⟩ := ok
    obtain ⟨low,tail⟩ := List.pairwise_cons.mp order
    rcases List.mem_cons.mp left with rfl|xs <;>
      rcases List.mem_cons.mp right with rfl|ys
    · rfl
    · exact (Nat.ne_of_lt (low _ ys) same).elim
    · exact (Nat.ne_of_lt (low _ xs) same.symm).elim
    · exact ih ⟨(List.forall_mem_cons.mp present).2,tail⟩ xs ys

theorem anti (ok : Sorted b w ds) (a : x ∈ ds) (c : y ∈ ds)
    (left : Beats b w x y) (right : Beats b w y x) : x = y := by
  have one := ok.1 _ a
  have two := ok.1 _ c
  exact unique_key ok a c (Nat.le_antisymm (monotone one two left.1 right.2)
    (monotone two one right.1 left.2))

theorem scan_cover (wide : 0 < w) (ok : Sorted b w ds) (mem : x ∈ ds) :
    ∃ y ∈ frontier b w ds, Beats b w y x := by
  have root := (order b w).basic ds
  obtain ⟨z,hit,better⟩ := root.covers _ mem
  refine ⟨z,(exact wide ok).mpr ⟨root.valid _ hit,?_⟩,better⟩
  intro i inside before
  obtain ⟨u,seen,low⟩ := root.covers i inside
  have equal := (order b w).unique root.separate seen hit ((order b w).trans low before)
  subst u
  exact anti ok inside (root.valid _ hit) before low

def select (b : Books) (w : Nat) (ds : List Nat) := frontier b w (Bank.partialSet b w ds)

theorem total (b : Books) (wide : 0 < w) (ds : List Nat) :
    (order b w).Frontier (fun x => x ∈ ds ∧ Live b x) (select b w ds) := by
  obtain ⟨ok,_,small,all⟩ := Bank.collected b w ds
  have stable : (select b w ds).Sublist (Bank.partialSet b w ds) := subset ..
  refine ⟨fun x hit => ⟨small (stable.subset hit),ok.1 x (stable.subset hit)⟩,?_,?_⟩
  · rintro x ⟨hit,live⟩
    obtain ⟨u,seen,low⟩ := all x hit live
    obtain ⟨v,mem,left⟩ := scan_cover wide ok seen
    exact ⟨_,mem,(order b w).trans left low⟩
  · have sorted := ok.2.sublist stable
    refine List.Pairwise.imp_of_mem (p := sorted) ?_
    intro i j a c lt
    have one := (exact wide ok).mp a
    have two := (exact wide ok).mp c
    have diff : i ≠ j := fun eq => Nat.ne_of_lt lt (congrArg _ eq)
    exact ⟨fun le => diff (two.2 i one.1 le),fun le => diff (one.2 j two.1 le).symm⟩

end RCompress.Deflate.Learned.Skyline
