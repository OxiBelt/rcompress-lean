import RCompress.Cost.ParetoPhase

namespace RCompress.Zstd.FSE.Sparse.Frontier

def place (y : Label) (xs : List Label) :=
  if xs.any (fun x => decide (Dominates x y)) then xs
  else y :: xs.filter (fun x => !decide (Dominates y x))

def Free (xs : List Label) := xs.Pairwise fun x y => ¬Dominates x y ∧ ¬Dominates y x

variable {x y : Label} {xs : List Label}

theorem selected (m : x ∈ place y xs) : x = y ∨ x ∈ xs := by
  rw [place] at m;split at m
  · exact .inr m
  · exact (List.mem_cons.mp m).imp_right (fun m => (List.mem_filter.mp m).1)

theorem cover (h : x = y ∨ x ∈ xs) :
    ∃ z ∈ place y xs, Dominates z x := by
  unfold place
  split
  next already =>
    rcases h with rfl|mem
    · obtain ⟨z,seen,ok⟩ := List.any_eq_true.mp already
      exact ⟨z,seen,of_decide_eq_true ok⟩
    · exact ⟨x,mem,Dominates.refl _⟩
  next =>
    by_cases beats : Dominates y x
    · exact ⟨y,List.mem_cons_self,beats⟩
    have ne : x ≠ y := by rintro rfl;exact beats (Dominates.refl _)
    exact ⟨x,List.mem_cons_of_mem _ (List.mem_filter.mpr ⟨h.resolve_left ne,by simp [beats]⟩),
      Dominates.refl _⟩

theorem free (h : Free xs) (y : Label) : Free (place y xs) := by
  rw [place]
  split
  · exact h
  next unmatched =>
    rw [Free,List.pairwise_cons]
    refine ⟨?_,h.filter _⟩
    intro z hit
    obtain ⟨m,notLess⟩ := List.mem_filter.mp hit
    exact ⟨by simpa using notLess,fun hz =>
      unmatched (List.any_eq_true.mpr ⟨z,m,decide_eq_true hz⟩)⟩

theorem capacity (h : Free xs)
    (same : ∀ a ∈ xs, ∀ b ∈ xs, a.total = b.total ∧ a.run = b.run) : xs.length ≤ 8 := by
  let marks := xs.map (fun a => a.head%8)
  have unique : marks.Nodup := by
    rw [List.Nodup,List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ h
    intro a b m n both eq
    obtain ⟨t,r⟩ := same a m b n
    exact (comparable t r eq).elim both.1 both.2
  have fit : marks ⊆ List.range 8 := by
    intro k m
    obtain ⟨a,_,rfl⟩ := List.mem_map.mp m
    exact List.mem_range.mpr (Nat.mod_lt _ (by decide))
  simpa [marks] using unique.length_le_of_subset fit

def collect (xs : List Label) := xs.foldl (fun old x => place x old) []

theorem gather (xs seed : List Label) (init : Free seed) :
    let out := xs.foldl (fun old x => place x old) seed
    Free out ∧ out ⊆ seed ++ xs ∧ ∀ x ∈ seed ++ xs, ∃ y ∈ out, Dominates y x := by
  induction xs generalizing seed with
  | nil => exact ⟨init,by simp,by simp;exact fun x m => ⟨x,m,Dominates.refl _⟩⟩
  | cons x xs ih =>
    obtain ⟨ok,sub,all⟩ := ih (place x seed) (free init x)
    refine ⟨ok,?_,?_⟩
    · intro y m
      rcases List.mem_append.mp (sub m) with earlier|tail
      · rcases selected earlier with rfl|hit
        · exact List.mem_append_right _ List.mem_cons_self
        · exact List.mem_append_left _ hit
      · exact List.mem_append_right _ (List.mem_cons_of_mem _ tail)
    · intro a seen
      by_cases last : a ∈ xs
      · exact all a (List.mem_append_right _ last)
      have h : a = x ∨ a ∈ seed := by simp [last] at seen;exact seen.symm
      obtain ⟨y,m,d⟩ := cover h
      obtain ⟨z,k,f⟩ := all y (List.mem_append_left _ m)
      exact ⟨z,k,f.trans d⟩

theorem collected (xs : List Label) :
    Free (collect xs) ∧ collect xs ⊆ xs ∧ ∀ x ∈ xs, ∃ y ∈ collect xs, Dominates y x :=
  gather xs [] (by simp [Free])

end RCompress.Zstd.FSE.Sparse.Frontier
