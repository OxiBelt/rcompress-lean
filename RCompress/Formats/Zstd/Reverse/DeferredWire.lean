import RCompress.Formats.Zstd.Reverse.DeferredPlanner
import RCompress.Formats.Zstd.Reverse.MergeVectors

namespace RCompress.Zstd.Backward.Deferred.Bank
open LZ Wave Wave.Joint

def selected (r : Joined.Request) (xs : List Cell) (b : Repeats) :=
  (Project.prune Deferred.view (settle r xs b)).map (·.tokens)

def plans (r : Joined.Request) (bs : List Repeats) :=
  let root := prepare r
  bs.map (selected r root)

theorem projected (r : Joined.Request) (bs : List Repeats) :
    plans r bs = bs.map (fun b => Deferred.planner.plans ⟨r,b⟩) := by
  apply List.map_congr_left
  intro b _
  rw [selected,shared];rfl

def initialPlans : Fuse.Planner where
  plans q := selected q.task (prepare q.task) q.start
  good := by
    intro q ts ok seen
    rw [selected,shared] at seen
    exact Deferred.planner.good ok seen
  exact := by
    intro q p ok
    rw [selected,shared]
    exact Deferred.planner.exact ok

theorem same_plans (q : Search.Query) :
    initialPlans.plans q = Deferred.planner.plans q := by
  change selected _ _ _ = _
  rw [selected,shared]
  rfl

theorem same_choices (q : Search.Query) :
    Fuse.Wire.options initialPlans q = Fuse.Wire.options Deferred.planner q := by
  rw [Fuse.Wire.options,Fuse.Wire.options,Fuse.Wire.choices,Fuse.Wire.choices,same_plans]

end RCompress.Zstd.Backward.Deferred.Bank
