import RCompress.Formats.Zstd.Reverse.DeferredMachine

namespace RCompress.Zstd.Backward.Deferred
open LZ Wave Wave.Joint

variable {q : Search.Query} {ts : List Token} {x : Deferred.Row} {k : Nat}

theorem surrogate (route : q.task.work.routes ts) (small : q.task.source.length ≤ 131072)
    (plan : Post.Scheduled q.task ts k) :
    attained q ((machine q).cost (Fuse.fold ts),k) ∧
    (machine q).cost (Fuse.fold ts) / 8 + Fuse.saving ts (Fuse.fold ts) ≤
      (machine q).cost ts / 8 := by
  have closed := Fuse.bounded (r := q.task) small ts route
  obtain ⟨_,prog,_,sched,len⟩ := plan
  have legal := q.task.work.sound _ route
  refine ⟨cost closed ⟨_,(Fuse.related ts).program prog,_,sched,len⟩,?_⟩
  rw [projected q (q.task.work.sound _ closed),projected q legal]
  exact (Fuse.related ts).priced legal small q.start

theorem normal (wide : 0 < q.task.width) (small : q.task.source.length ≤ 131072)
    (hit : x ∈ solve q) : Anchor.normal x.tokens := by
  obtain ⟨route,sched,_,_⟩ := fine wide hit
  have row := (valid wide).valid _ hit
  have amount := congrArg Prod.fst ((machine q).projection q.task.work.sound wide row)
  change x.price.1 = (machine q).cost x.tokens at amount
  by_cases good : Anchor.normal x.tokens
  · exact good
  obtain ⟨existsNew,le⟩ := surrogate (q := q) route small sched
  have less := Fuse.strict good
  unfold Fuse.saving Fuse.drop at le
  have low : (machine q).cost (Fuse.fold x.tokens) < x.price.1 := by omega
  have same := efficient wide hit _ existsNew ⟨Nat.le_of_lt low,Nat.le_refl _⟩
  exact (Nat.ne_of_lt low (congrArg Prod.fst same)).elim

theorem good (wide : 0 < q.task.width) (small : q.task.source.length ≤ 131072)
    (hit : x ∈ solve q) : Fuse.Good q x.tokens := by
  have row := (valid wide).valid _ hit
  exact ⟨row.1,row.2.2.2.1.required_le,normal wide small hit⟩

end RCompress.Zstd.Backward.Deferred
