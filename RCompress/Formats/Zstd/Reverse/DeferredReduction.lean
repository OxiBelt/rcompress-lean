import RCompress.Formats.Zstd.Reverse.DeferredPrices

namespace RCompress.Zstd.Backward.Deferred
open LZ Wave Wave.Joint

def chosen (q : Search.Query) := Project.prune Deferred.view (solve q)

variable {q : Search.Query} {p : Price} {x : Deferred.Row}

theorem validPrice (wide : 0 < q.task.width) (small : q.task.source.length ≤ 131072)
    (hit : x ∈ solve q) : Fuse.DirectPrice q q.task.work.routes (view x) := by
  obtain ⟨route,plan,eq,_⟩ := fine wide hit
  exact ⟨x.tokens,route,normal wide small hit,(congrArg Prod.fst eq).symm,plan⟩

theorem covers (wide : 0 < q.task.width) (p : Price)
    (ok : Fuse.DirectPrice q q.task.work.routes p) :
    ∃ x ∈ solve q, Under (view x) p := by
  obtain ⟨ts,seen,_,charged,plan⟩ := ok
  have possible := cost (q := q) seen plan
  obtain ⟨x,hit,small,low⟩ := (valid wide).covers _ possible
  have projected := projected q (q.task.work.sound _ seen)
  exact ⟨_,hit,Nat.le_trans (Nat.div_le_div_right small) (Nat.le_of_eq (projected.trans charged)),low⟩

theorem projected_frontier (wide : 0 < q.task.width) (small : q.task.source.length ≤ 131072) :
    p ∈ (chosen q).map view ↔ Project.Minimal (Fuse.DirectPrice q q.task.work.routes) p :=
  Project.exact _ (fun _ hit => validPrice wide small hit) (covers wide)

theorem member (hit : x ∈ chosen q) : x ∈ solve q :=
  ((Project.order _).basic _).valid _ hit

theorem count_bound (q : Search.Query) (wide : 0 < q.task.width) :
    (chosen q).length ≤ q.task.source.length+1 :=
  Nat.le_trans (Preference.length ..) (count wide)

end RCompress.Zstd.Backward.Deferred
