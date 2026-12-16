import RCompress.Formats.Deflate.Learned.SkylineScan

namespace RCompress.Deflate.Learned.Skyline
open LZ Wave RCompress.Deflate.Dynamic
variable {b : Books} {w d : Nat} {xs ys ds : List Nat}

def frontier (b : Books) (w : Nat) (xs : List Nat) := scan b w xs 0 29

def Winner (b : Books) (w : Nat) (xs : List Nat) (d : Nat) :=
  d ∈ xs ∧ ∀ z ∈ xs, Beats b w z d → z = d

theorem point (one : d ∉ xs) (two : d ∉ ys) :
    d ∈ frontier b w (xs ++ d::ys) ↔
      (summary b w xs).lane < min w d ∧ fee b d < (summary b w ys).cost := by
  have avoid (lo hi : Nat) (zs : List Nat) (no : d ∉ zs) :
      d ∉ scan b w zs lo hi := fun hit => no ((subset ..).subset hit)
  rw [frontier,split_at b w xs (d::ys) 0 (Nat.le_refl _),List.mem_append,
    or_iff_right (avoid _ _ _ one),Nat.zero_max,step b w d ys _ (Nat.le_refl _),
    Nat.min_eq_left (bound b w ys).2]
  split
  next yes => exact iff_of_true List.mem_cons_self yes
  next no => exact iff_of_false (avoid _ _ _ two) no

theorem focus (wide : 0 < w) (ordered : Sorted b w (xs ++ d::ys)) :
    d ∈ frontier b w (xs ++ d::ys) ↔ Winner b w (xs ++ d::ys) d := by
  obtain ⟨live,sorted⟩ := ordered
  rw [List.pairwise_append,List.pairwise_cons] at sorted
  have low (e) (hit : e ∈ xs) : key b w e < key b w d :=
    sorted.2.2 _ hit _ List.mem_cons_self
  have high (e) (hit : e ∈ ys) : key b w d < key b w e :=
    sorted.2.1.1 _ hit
  have before : d ∉ xs := fun h => Nat.lt_irrefl _ (low _ h)
  have after : d ∉ ys := fun h => Nat.lt_irrefl _ (high _ h)
  have middle : d ∈ xs ++ d::ys := List.mem_append.mpr (.inr List.mem_cons_self)
  have valid := live _ middle
  have left (e) (h : e ∈ xs) := live e (List.mem_append.mpr (.inl h))
  have right (e) (h : e ∈ ys) := live e (List.mem_append.mpr (.inr (List.mem_cons_of_mem _ h)))
  rw [point before after,betterLane,cheaper]
  constructor
  · rintro ⟨⟨_,first⟩,_,last⟩
    refine ⟨middle,?_⟩
    intro e hit yes
    rcases List.mem_append.mp hit with a|c
    · exact ((Nat.not_le_of_gt (first _ a)) ((forward (left _ a) valid (low _ a)).mp yes)).elim
    rcases List.mem_cons.mp c with eq|a
    · exact eq
    · exact ((Nat.not_le_of_gt (last _ a)) ((reverse valid (right _ a) (high _ a)).mp yes)).elim
  · rintro ⟨_,best⟩
    have limit := (Learned.inside valid.has).2.1
    refine ⟨⟨Nat.lt_min.mpr ⟨wide,valid.1⟩,?_⟩,Nat.lt_succ_of_le limit,?_⟩
    · intro e hit
      apply Nat.lt_of_not_ge
      intro fail
      have eq := best e (List.mem_append.mpr (.inl hit))
        ((forward (left _ hit) valid (low _ hit)).mpr fail)
      exact before (eq ▸ hit)
    · intro e hit
      apply Nat.lt_of_not_ge
      intro fail
      have eq := best e (List.mem_append.mpr (.inr (List.mem_cons_of_mem _ hit)))
        ((reverse valid (right _ hit) (high _ hit)).mpr fail)
      exact after (eq ▸ hit)

theorem exact (wide : 0 < w) (ordered : Sorted b w ds) :
    d ∈ frontier b w ds ↔ Winner b w ds d := by
  by_cases mem : d ∈ ds
  · obtain ⟨_,_,rfl⟩ := List.mem_iff_append.mp mem
    exact focus wide ordered
  · exact iff_of_false (fun h => mem ((subset ..).subset h)) (fun h => mem h.1)

end RCompress.Deflate.Learned.Skyline
