import RCompress.Formats.Zstd.Reverse.MergePlanner
import RCompress.Formats.Zstd.Reverse.DeferredReduction

namespace RCompress.Zstd.Backward.Deferred
open LZ Wave Wave.Joint

variable {q : Search.Query} {p : Price} {x : Deferred.Row}

theorem physical (ok : Fuse.ReadyQuery q) :
    p ∈ (chosen q).map view ↔
      Project.Minimal (Search.Physical q q.task.work.routes) p :=
  (projected_frontier ok.wide ok.small).trans
    (Fuse.frontier q.task.work.sound (Fuse.bounded ok.small) ok.small ok.diff).symm

theorem joint (s : Search.Solver) (ok : Fuse.ReadyQuery q) :
    p ∈ (chosen q).map view ↔ p ∈ (s.solve q).map Search.view :=
  (physical ok).trans (s.restricted ok.wide ok.small).symm

theorem all_products (ok : Fuse.ReadyQuery q) (deep : q.task.work.Full) :
    p ∈ (chosen q).map view ↔ p ∈ Search.Product.reference q :=
  (joint Search.baseline ok).trans (Search.baseline.exact ok.wide ok.small deep)

theorem execute (ok : Fuse.ReadyQuery q) (hit : x ∈ chosen q) (old : Tracks) :
    let start := {old with repeats := q.start}
    let offer := Fuse.offer start x.tokens
    offer.Sound start q.task.source ∧ offer.payload.length = (view x).1 ∧
      x.run q.task.width q.task.work.cap [] = some q.task.source ∧
      x.price.2 = Post.cost q.task x.tokens := by
  have valid := good ok.wide ok.small (member hit)
  have ⟨_,_,same,run⟩ := fine ok.wide (member hit)
  have ⟨legal,fee⟩ := valid.deliver ok.small ok.diff old
  exact ⟨legal,fee.trans (congrArg Prod.fst same.symm),run,congrArg Prod.snd same⟩

end RCompress.Zstd.Backward.Deferred
