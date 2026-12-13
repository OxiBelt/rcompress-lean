import RCompress.Cost.ScheduleBound

namespace RCompress.Retention

variable {S V : Type}

/-- Myopic reference. Prefer a hold on ties. -/
def quick : List (Row S V) → S → List (Action S V)
  | [],_ => []
  | r::rs,s =>
    let a := (r.keep s :: r.menu).minOn (fun x => x.item.fee) (by simp)
    a :: quick rs a.state

theorem quick_ok (rows : List (Row S V)) (s : S) : Walk rows s (quick rows s) := by
  induction rows generalizing s with
  | nil => exact .nil s
  | cons r rs ih =>
    rw [quick]
    exact .step (List.mem_cons.mp List.minOn_mem) (ih _)

end RCompress.Retention

namespace RCompress.Zstd.Schedule
open Retention

def augmented (sample : Bytes) : Library :=
  let global := trained sample
  fun xs => pair xs ++ global

variable {a b : Library} {src : Group.Source} {n : Nat} {xs : Bytes} {s : Tree} {path : List Step}

def Contains (big small : Library) := ∀ xs, small xs ⊆ big xs

theorem pair_more : Contains pair trained := by
  intro ys
  rw [trained,pair]
  split
  · dsimp only
    split
    · exact List.Subset.refl _
    · split <;> simp
  · simp

theorem extra (sample : Bytes) : Contains (augmented sample) pair := fun _ =>
  List.subset_append_left _ _

theorem extend {k : Nat} (le : Contains b a) (ok : Walk (chunks a src n xs k) s path) :
    Walk (chunks b src n xs k) s path := by
  have sub (ys : Bytes) (last : Bool) :
      (row a src last ys).menu ⊆ (row b src last ys).menu := by
    intro x m
    obtain ⟨seed,mem,hit⟩ := List.mem_filterMap.mp m
    exact List.mem_filterMap.mpr ⟨seed,le _ mem,hit⟩
  induction k generalizing xs s path with
  | zero =>
    rw [chunks] at ok ⊢
    cases ok with
    | step first rest => exact .step (first.imp_right (fun h => sub _ _ h)) rest
  | succ k ih =>
    rw [chunks] at ok ⊢
    cases ok with
    | step first rest => exact .step (first.imp_right (fun h => sub _ _ h)) (ih rest)

theorem monotone (le : Contains b a) (src : Group.Source) (n : Nat) (xs : Bytes) :
    (frame b src n xs).length ≤ (frame a src n xs).length :=
  optimum (extend le (chosen_ok _))

theorem beatsQuick (lib : Library) (src : Group.Source) (n : Nat) (xs : Bytes) :
    (frame lib src n xs).length ≤ (render (quick (prepare lib src n xs) none)).length :=
  optimum (quick_ok _ _)

end RCompress.Zstd.Schedule
