import RCompress.Cost.ZstdDominance

namespace RCompress.Zstd.Quotient
open FSE

theorem triangle (a b c : Nat) : penalty a c ≤ penalty a b + penalty b c := by
  simp only [penalty]
  repeat' first | omega | split

variable {x y z : Label}

theorem Label.le.refl (x : Label) : x.le x := by simp [Label.le,gap,penalty]

theorem Label.le.trans (a : x.le y) (b : y.le z) : x.le z := by
  have := triangle x.state.ll y.state.ll z.state.ll
  have := triangle x.state.ml y.state.ml z.state.ml
  simp only [Label.le,gap] at a b ⊢
  omega

/-- At the same ML class the one-bit allowance for the other
    column makes the order total on integral costs. -/
theorem comparable (same : x.state.ml = y.state.ml) : x.le y ∨ y.le x := by
  simp only [Label.le,gap,same,penalty]
  repeat' first | omega | split

namespace Frontier

variable {α : Type} {key : α → Label} {xs ys zs : List α} {u v : α}

def Covers (key : α → Label) (xs ys : List α) :=
  ∀ v ∈ ys, ∃ u ∈ xs, (key u).le (key v)

def Apart (key : α → Label) (x y : α) := ¬ (key x).le (key y) ∧ ¬ (key y).le (key x)

def Minimal (key : α → Label) (xs : List α) := xs.Pairwise (Apart key)

structure Good (key : α → Label) (xs ys : List α) : Prop where
  sub : xs ⊆ ys
  cover : Covers key xs ys
  apart : Minimal key xs

theorem Covers.refl (key : α → Label) (xs : List α) : Covers key xs xs :=
  fun v mem => ⟨v,mem,Label.le.refl _⟩

theorem Covers.trans (one : Covers key xs ys) (two : Covers key ys zs) : Covers key xs zs := by
  intro v mem
  obtain ⟨y,hy,le⟩ := two _ mem
  obtain ⟨x,hx,first⟩ := one _ hy
  exact ⟨x,hx,first.trans le⟩

theorem three (minimal : Minimal key xs)
    (ok : ∀ x ∈ xs, (key x).state.Valid) : xs.length ≤ 3 := by
  let m := fun x => (key x).state.ml
  have unique : (xs.map m).Nodup := by
    rw [List.Nodup,List.pairwise_map]
    exact List.Pairwise.imp (fun h eq => (comparable eq).elim h.1 h.2) minimal
  have sub : xs.map m ⊆ List.range 3 := by
    intro v mem
    obtain ⟨x,h,rfl⟩ := List.mem_map.mp mem
    exact List.mem_range.mpr (ok _ h).2
  simpa using List.Nodup.length_le_of_subset unique sub

def add (key : α → Label) (x : α) (xs : List α) :=
  if xs.any (fun v => decide ((key v).le (key x))) then xs
  else x :: xs.filter (fun v => decide (¬ (key x).le (key v)))

theorem added (ok : Good key xs ys) (x : α) :
    Good key (add key x xs) (x::ys) := by
  rw [add]
  split
  next discard =>
    refine ⟨fun _ mem => List.mem_cons_of_mem _ (ok.sub mem),?_,ok.apart⟩
    intro v mem
    rcases List.mem_cons.mp mem with rfl | tail
    · obtain ⟨u,h,w⟩ := List.any_eq_true.mp discard
      exact ⟨u,h,of_decide_eq_true w⟩
    · exact ok.cover _ tail
  next keep =>
    have avoids (u : α) (mem : u ∈ xs) : ¬ (key u).le (key x) :=
      fun h => keep (List.any_eq_true.mpr ⟨u,mem,decide_eq_true h⟩)
    refine ⟨?_,?_,?_⟩
    · exact List.cons_subset_cons _ (fun _ mem => ok.sub (List.mem_filter.mp mem).1)
    · intro v hv
      rcases List.mem_cons.mp hv with rfl | tail
      · exact ⟨_,List.mem_cons_self,Label.le.refl _⟩
      obtain ⟨z,hz,le⟩ := ok.cover _ tail
      by_cases loses : (key x).le (key z)
      · exact ⟨_,List.mem_cons_self,loses.trans le⟩
      · exact ⟨z,List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨hz,decide_eq_true loses⟩),le⟩
    · refine List.pairwise_cons.mpr ⟨?_,List.Pairwise.filter _ ok.apart⟩
      intro v mem
      obtain ⟨there,accept⟩ := List.mem_filter.mp mem
      exact ⟨of_decide_eq_true accept,avoids _ there⟩

def prune (key : α → Label) (xs : List α) := xs.foldr (add key) []

theorem pruned (key : α → Label) (xs : List α) : Good key (prune key xs) xs := by
  induction xs with
  | nil => exact ⟨fun _ h => h,Covers.refl key [],List.Pairwise.nil⟩
  | cons u xs ih => exact added ih u

theorem bound (ok : ∀ x ∈ xs, (key x).state.Valid) : (prune key xs).length ≤ 3 :=
  three (pruned key xs).apart (fun _ h => ok _ ((pruned key xs).sub h))

theorem tight_three :
    (prune id [Label.mk ⟨0,2⟩ 9,⟨⟨1,1⟩,9⟩,⟨⟨2,0⟩,9⟩]).length = 3 := by decide +kernel

end Frontier
end RCompress.Zstd.Quotient
