import RCompress.Algorithms.Waves.WaveRecurrence

namespace RCompress.LZ.Wave

/-- Cost with an ordered, nondecreasing extension for each issued
    mode. No commutativity, additivity or scalarization is needed. -/
structure Metric (α : Type) where
  start : α
  step : α → Mode → α
  le : α → α → Prop
  decideLe : ∀ x y, Decidable (le x y)
  refl : ∀ x, le x x
  trans : ∀ {x y z}, le x y → le y z → le x z
  equal : ∀ {x y}, le x y → le y x → x = y
  monotone : ∀ {x y}, le x y → ∀ m, le (step x m) (step y m)
  grows : ∀ x m, le x (step x m)

namespace Metric
variable {α : Type} (g : Metric α)

def score (ts : List Task) := (ts.map Task.mode).foldl g.step g.start

theorem next (ts : List Task) (m : Mode) (n : Nat) :
    g.score (ts++[⟨m,n⟩]) = g.step (g.score ts) m := by
  rw [score,List.map_append,List.foldl_append];rfl

theorem increasing (x : α) (ms : List Mode) : g.le x (ms.foldl g.step x) := by
  induction ms generalizing x with
  | nil => exact g.refl _
  | cons m ms ih => exact g.trans (g.grows x m) (ih _)

theorem prefixPrice {us ts : List Task} (h : List.IsPrefix (us.map Task.mode) (ts.map Task.mode)) :
    g.le (g.score us) (g.score ts) := by
  obtain ⟨tail,eq⟩ := h
  rw [score,score,← eq,List.foldl_append]
  exact g.increasing _ _

variable {menu : List Mode} {xs : List Op} {ts : List Task} {e : Nat}

theorem reduce (ok : Schedule menu (xs.take e) ts) (pos : 0 < e) (fit : e ≤ xs.length) :
    ∃ m ∈ menu, ∃ pre, let l := earliest xs m e
      l < e ∧ Schedule menu (xs.take l) pre ∧ g.le (g.step (g.score pre) m) (g.score ts) := by
  obtain ⟨i,m,p,mem,le,lt,head,rfl⟩ := lastAt ok pos fit
  obtain ⟨us,valid,order⟩ := head.truncate (earliest xs m e)
  rw [List.take_take,Nat.min_eq_left le] at valid
  rw [g.next]
  exact ⟨m,mem,us,Nat.lt_of_le_of_lt le lt,valid,g.monotone (g.prefixPrice order) m⟩

end Metric
end RCompress.LZ.Wave

namespace RCompress.LZ.Wave

structure Label (α : Type) where
  price : α
  rev : List Task
  deriving Repr

def Label.tasks {α : Type} (x : Label α) := x.rev.reverse

namespace Metric

variable {α : Type} (g : Metric α)

def test (x y : α) : Bool := @decide _ (g.decideLe x y)

theorem yes (x y : α) : g.test x y ↔ g.le x y :=
  @decide_eq_true_eq _ (g.decideLe x y) |>.to_iff

def apart (x y : Label α) := ¬g.le x.price y.price ∧ ¬g.le y.price x.price

def insert (x : Label α) (prior : List (Label α)) :=
  if prior.any (fun z => g.test z.price x.price) then prior
  else x :: prior.filter (fun z => !g.test x.price z.price)

def prune (pool : List (Label α)) := pool.foldr g.insert []

structure Covers (kept original : List (Label α)) : Prop where
  sub : kept ⊆ original
  reach : ∀ x ∈ original, ∃ y ∈ kept, g.le y.price x.price

theorem put (x : Label α) (ys : List (Label α)) :
    g.Covers (g.insert x ys) (x::ys) ∧
    (ys.Pairwise g.apart → (g.insert x ys).Pairwise g.apart) := by
  rw [insert]
  split
  next old =>
    obtain ⟨z,seen,le⟩ := List.any_eq_true.mp old
    refine ⟨⟨fun _ h => List.mem_cons_of_mem _ h,?_⟩,id⟩
    intro y mem
    rcases List.mem_cons.mp mem with eq|tail
    · subst y;exact ⟨z,seen,(g.yes ..).mp le⟩
    · exact ⟨y,tail,g.refl _⟩
  next fresh =>
    refine ⟨⟨List.cons_subset_cons _ (fun _ h => (List.mem_filter.mp h).1),?_⟩,?_⟩
    · intro z found
      by_cases h : g.le x.price z.price
      · exact ⟨_,List.mem_cons_self,h⟩
      · have ne : z ≠ x := by intro eq;subst z;exact h (g.refl _)
        have mem := (List.mem_cons.mp found).resolve_left ne
        exact ⟨z,List.mem_cons_of_mem _ (List.mem_filter.mpr
          ⟨mem,by simp [Bool.eq_false_iff.mpr (fun e => h ((g.yes ..).mp e))]⟩),g.refl _⟩
    · intro ok
      refine List.pairwise_cons.mpr ⟨?_,ok.filter _⟩
      intro z mem
      obtain ⟨inSet,no⟩ := List.mem_filter.mp mem
      refine ⟨?_,fun h => fresh (List.any_eq_true.mpr ⟨z,inSet,(g.yes ..).mpr h⟩)⟩
      intro bad
      simp [(g.yes ..).mpr bad] at no

theorem trimmed (pool : List (Label α)) :
    g.Covers (g.prune pool) pool ∧ (g.prune pool).Pairwise g.apart := by
  induction pool with
  | nil => exact ⟨⟨fun _ h => h,fun _ h => False.elim (by cases h)⟩,List.Pairwise.nil⟩
  | cons x xs ih =>
    have h := g.put x (g.prune xs)
    refine ⟨⟨List.Subset.trans h.1.sub (List.cons_subset_cons _ ih.1.sub),?_⟩,h.2 ih.2⟩
    intro z mem
    rcases List.mem_cons.mp mem with rfl|prev
    · exact h.1.reach _ List.mem_cons_self
    · obtain ⟨y,hy,le⟩ := ih.1.reach z prev
      obtain ⟨u,hu,small⟩ := h.1.reach y (List.mem_cons_of_mem _ hy)
      exact ⟨u,hu,g.trans small le⟩

end Metric
end RCompress.LZ.Wave

namespace RCompress.LZ.Wave.Metric

variable {α : Type} (g : Metric α)

theorem unique {keep : List (Label α)} (ok : keep.Pairwise g.apart)
    {x y : Label α} (one : x ∈ keep) (two : y ∈ keep) (le : g.le x.price y.price) : x = y := by
  induction keep with
  | nil => contradiction
  | cons a xs ih =>
    obtain ⟨first,more⟩ := List.pairwise_cons.mp ok
    rcases List.mem_cons.mp one with eq|m
    · subst x
      rcases List.mem_cons.mp two with eq|m
      · exact eq.symm
      · exact ((first y m).1 le).elim
    · rcases List.mem_cons.mp two with eq|n
      · subst y;exact ((first x m).2 le).elim
      · exact ih more m n

end RCompress.LZ.Wave.Metric

namespace RCompress.LZ.Wave.WidthExample

def ops : List Op := [.byte 65,.byte 66]
def mode : Mode := ⟨2,0⟩
def one : List Task := [⟨mode,2⟩]
def two : List Task := [⟨mode,1⟩,⟨mode,1⟩]
def quadratic (ts : List Task) := (ts.map fun t => t.lanes*t.lanes).sum

theorem failure : Schedule [mode] ops one ∧ Schedule [mode] ops two ∧
    earliest ops mode 2 = 0 ∧ quadratic two < quadratic one := by
  rw [← plans,← plans]
  decide +kernel

end RCompress.LZ.Wave.WidthExample
