import RCompress.Algorithms.GroupMenu

namespace RCompress.Brotli.Common

variable {d c : Nat} {xs : List Client} {m : Use}

theorem Test.ordered (x : Test) : x.picks.Pairwise (· < ·) := by
  unfold picks
  dsimp only
  split
  · simp
  · rw [ends];split <;> simp;omega
  next i _ =>
    split
    · simp
    next pos =>
      simp only [List.pairwise_cons,List.pairwise_append,List.forall_mem_append]
      have known := (gap_count i (x.last-1)).2
      simp [known]
      refine ⟨⟨fun _ mem => (gaps_iff.mp mem).1,by omega⟩,?_⟩
      intro z mem
      have := (gaps_iff.mp mem).2.1
      omega

theorem present (ok : Valid d xs) (m : Use) :
    optimalCut d xs ∈ menu d xs m := by
  apply (menus ok).mpr
  rw [efficient_iff ok]
  obtain ⟨yes,high⟩ := optimal ok
  exact ⟨yes,fun z h lt => False.elim ((Nat.not_le_of_lt lt) (high z h))⟩

theorem sorted (d : Nat) (xs : List Client) (m : Use) :
    (menu d xs m).Pairwise (· < ·) := by
  cases m with
  | concurrent => exact Test.ordered _
  | sequential => exact (Test.ordered _).sublist List.filter_sublist

theorem count (ok : Valid d xs) (m : Use) : (menu d xs m).length ≤ 53 := by
  by_cases all : ∀ x ∈ xs, x.noWords
  · have matchFree : (gather d xs).interior = .free := by rw [fold,free]; exact all
    cases m with
    | concurrent => simp [menu,Test.picks,matchFree]
    | sequential =>
      refine Nat.le_trans (List.length_filter_le ..) ?_
      simp [Test.picks,matchFree]
  obtain ⟨x,mem,word⟩ := Classical.not_forall.mp all |>.imp
    (fun _ => fun h => not_imp.mp h)
  let values := (menu d xs m).map (fun k => x.choose k)
  have allowed (c : Nat) (hit : c ∈ menu d xs m) : x.Has d c :=
    ((efficient_iff ok).mp ((menus ok).mp hit)).1.2 _ mem
  have ordered : values.Pairwise (· < ·) := by
    unfold values
    rw [List.pairwise_map]
    exact (sorted d xs m).imp_of_mem fun {c e} hc he lt =>
      Client.strict (ok x mem) word (allowed c hc) (allowed e he) lt
  have unique := ordered.imp (fun a => Nat.ne_of_lt a)
  have subset : values ⊆ List.range' 10 53 := by
    intro j hit
    obtain ⟨c,inMenu,rfl⟩ := List.mem_map.mp hit
    obtain ⟨_,lo,hi,_⟩ := (Client.least (ok x mem) (allowed c inMenu)).1
    have high := (ok x mem).2.2.1
    exact List.mem_range'.mpr ⟨x.choose c-10,by omega,by omega⟩
  have bound := List.Nodup.length_le_of_subset (show values.Nodup from unique) subset
  simpa only [values,List.length_map,List.length_range'] using bound

end RCompress.Brotli.Common
