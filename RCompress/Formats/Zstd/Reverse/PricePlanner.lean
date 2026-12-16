import RCompress.Formats.Zstd.Reverse.PriceAnswer
import RCompress.Formats.Zstd.Reverse.DeferredAdmission
import RCompress.Formats.Zstd.Reverse.MergeBlocks

namespace RCompress.Zstd.Backward.Deferred.Reduce
open LZ Wave Wave.Joint

def proposals (q : Search.Query) := (solve q).map (·.tokens)
def select (q : Search.Query) := Project.prune (Fuse.fee q) (proposals q)

variable {q : Search.Query} {p : Price} {ts : List Token}

theorem good (ok : Fuse.ReadyQuery q) (hit : ts ∈ proposals q) : Fuse.Good q ts := by
  obtain ⟨_,seen,rfl⟩ := List.mem_map.mp hit
  exact (witness ok.wide ok.small seen).1

theorem covers (ok : Fuse.ReadyQuery q) (p : Price)
    (feasible : Fuse.DirectPrice q q.task.work.routes p) :
    ∃ xs ∈ proposals q, Under (Fuse.fee q xs) p := by
  obtain ⟨xs,seen,_,eq,plan⟩ := feasible
  have possible := Deferred.cost (q := q) seen plan
  obtain ⟨y,hit,low,issues⟩ := (valid ok.wide).covers _ (attained.mpr possible)
  have project := Deferred.projected q (q.task.work.sound _ seen)
  refine ⟨y.tokens,List.mem_map.mpr ⟨y,hit,rfl⟩,?_⟩
  rw [(witness ok.wide ok.small hit).2]
  exact ⟨Nat.le_trans (Nat.div_le_div_right low) (Nat.le_of_eq (project.trans eq)),issues⟩

theorem exact_prices (ok : Fuse.ReadyQuery q) :
    p ∈ (select q).map (Fuse.fee q) ↔
      Project.Minimal (Search.Physical q q.task.work.routes) p := by
  rw [Fuse.frontier q.task.work.sound (Fuse.bounded ok.small) ok.small ok.diff]
  exact Project.exact _ (fun _ hit => (good ok hit).costed ok.wide) (covers ok)

def planner : Fuse.Planner where
  plans := select
  good ok hit := good ok (((Project.order _).basic _).valid _ hit)
  exact := fun ok => exact_prices ok

theorem same_frontier (ok : Fuse.ReadyQuery q) :
    p ∈ (select q).map (Fuse.fee q) ↔ p ∈ (Deferred.chosen q).map Deferred.view :=
  (exact_prices ok).trans (Deferred.physical ok).symm

theorem oracle (ok : Fuse.ReadyQuery q) (deep : q.task.work.Full) :
    p ∈ (select q).map (Fuse.fee q) ↔ p ∈ Search.Product.reference q :=
  (same_frontier ok).trans (Deferred.all_products ok deep)

end RCompress.Zstd.Backward.Deferred.Reduce
