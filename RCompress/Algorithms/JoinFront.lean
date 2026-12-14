import RCompress.Algorithms.JoinEdge

namespace RCompress.Deflate.Splice.Align

theorem Metric.le.refl (u : Metric) : u.le u := by simp [le]

variable {u v w : Metric} {xs ys zs : List Quote}

theorem Metric.le.trans (a : u.le v) (b : v.le w) : u.le w := by
  unfold le at *;omega

theorem Metric.le.add (ok : u.le v) (extra : Metric) : (extra.plus u).le (extra.plus v) := by
  simp only [Metric.le,plus] at *;omega

theorem Metric.le.eq (a : u.le v) (b : v.le u) : u = v := by
  cases u;cases v;simp only [Metric.le,Metric.mk.injEq] at *;omega

structure Covers (xs ys : List Quote) : Prop where
  sub : xs ⊆ ys
  all : ∀ y ∈ ys, ∃ x ∈ xs, x.score.le y.score

theorem Covers.self (xs : List Quote) : Covers xs xs :=
  ⟨fun _ m => m,fun x m => ⟨x,m,.refl _⟩⟩

theorem Covers.trans (x : Covers xs ys) (y : Covers ys zs) : Covers xs zs := by
  refine ⟨List.Subset.trans x.sub y.sub,?_⟩
  intro a h
  obtain ⟨_,b,u⟩ := y.all a h
  obtain ⟨_,d,v⟩ := x.all _ b
  exact ⟨_,d,v.trans u⟩

def Apart (x y : Quote) := ¬ x.score.le y.score ∧ ¬ y.score.le x.score

def putOne (xs : List Quote) (x : Quote) :=
  if xs.any (fun y => decide (y.score.le x.score)) then xs else
  x :: xs.filter (fun y => !decide (x.score.le y.score))

theorem kept (x : Quote) (xs : List Quote) : Covers (putOne xs x) (x::xs) := by
  rw [putOne]
  split
  next skip =>
    obtain ⟨y,m,h⟩ := List.any_eq_true.mp skip
    refine ⟨fun _ t => List.mem_cons_of_mem _ t,?_⟩
    intro z hz
    rcases List.mem_cons.mp hz with eq|old
    · subst z;exact ⟨_,m,of_decide_eq_true h⟩
    · exact ⟨_,old,.refl _⟩
  next live =>
    refine ⟨?_,?_⟩
    · intro a h
      rcases List.mem_cons.mp h with eq|m
      · exact List.mem_cons.mpr (.inl eq)
      · exact List.mem_cons_of_mem _ (List.mem_filter.mp m).1
    intro y h
    by_cases le : x.score.le y.score
    · exact ⟨x,List.mem_cons_self,le⟩
    rcases List.mem_cons.mp h with eq|old
    · subst y;exact False.elim (le (.refl _))
    · exact ⟨y,List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨old,by simp [le]⟩),.refl _⟩

theorem clean (x : Quote) (prior : xs.Pairwise Apart) : (putOne xs x).Pairwise Apart := by
  rw [putOne]
  split
  next => exact prior
  next no =>
    refine List.pairwise_cons.mpr ⟨?_,prior.filter _⟩
    intro y hy
    obtain ⟨mem,strict⟩ := List.mem_filter.mp hy
    exact ⟨by simpa using strict,fun le => no (List.any_eq_true.mpr ⟨_,mem,decide_eq_true le⟩)⟩

def trim (xs : List Quote) := xs.foldr (fun x frontier => putOne frontier x) []

theorem completeTrim (xs : List Quote) : Covers (trim xs) xs ∧ (trim xs).Pairwise Apart := by
  induction xs with
  | nil => exact ⟨.self _,.nil⟩
  | cons x xs ih =>
    refine ⟨(kept x _).trans ?_,clean x ih.2⟩
    refine ⟨List.cons_subset_cons x ih.1.sub,?_⟩
    intro y seen
    rcases List.mem_cons.mp seen with eq|old
    · subst y;exact ⟨x,List.mem_cons_self,.refl _⟩
    · obtain ⟨z,l,h⟩ := ih.1.all y old
      exact ⟨z,List.mem_cons_of_mem _ l,h⟩

end RCompress.Deflate.Splice.Align
