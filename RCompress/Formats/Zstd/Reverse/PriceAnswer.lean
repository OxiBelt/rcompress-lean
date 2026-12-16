import RCompress.Formats.Zstd.Reverse.PriceMachine
import RCompress.Formats.Zstd.Reverse.DeferredPrices

namespace RCompress.Zstd.Backward.Deferred.Reduce
open LZ Wave Wave.Joint

abbrev Row := Solution Reduce.State Unit

def solve (q : Search.Query) := q.task.work.solve (machine q).tariff

variable {q : Search.Query} {p : Price} {x : Reduce.Row}

theorem attained : Attained (machine q).tariff q.task.work.routes q.task.width q.task.work.cap p ↔
    Deferred.attained q p := by
  simp only [Deferred.attained,Attained,Machine.charges,Reduce.cost]

theorem efficient : Efficient (machine q).tariff q.task.work.routes q.task.width q.task.work.cap p ↔
    Efficient (Deferred.machine q).tariff q.task.work.routes q.task.width q.task.work.cap p := by
  simp only [Efficient,Attained,Machine.charges,Reduce.cost]

theorem valid (wide : 0 < q.task.width) :
    Answer (machine q).tariff q.task.work.routes q.task.width q.task.work.cap (solve q) :=
  q.task.work.valid _ wide

theorem equal_prices (wide : 0 < q.task.width) :
    p ∈ (solve q).map Solution.price ↔ p ∈ (Deferred.solve q).map Solution.price :=
  (valid wide).exact.trans (efficient.trans (Deferred.valid wide).exact.symm)

theorem normal (wide : 0 < q.task.width) (small : q.task.source.length ≤ 131072)
    (hit : x ∈ solve q) : Anchor.normal x.tokens := by
  have cert := valid wide
  have real := cert.valid x hit
  have orig := efficient.mp (cert.exact.mp (List.mem_map.mpr ⟨x,hit,rfl⟩))
  have eq := congrArg Prod.fst ((machine q).projection q.task.work.sound wide real)
  change x.price.1 = (machine q).cost x.tokens at eq
  rw [cost] at eq
  by_cases good : Anchor.normal x.tokens
  · exact good
  obtain ⟨feasible,lo⟩ := Deferred.surrogate (q := q) (k := x.price.2) real.1 small
    ⟨_,real.2.2.2.1,_,real.2.2.2.2⟩
  have drop := Fuse.strict good
  unfold Fuse.saving Fuse.drop at lo
  have cheaper : (Deferred.machine q).cost (Fuse.fold x.tokens) < x.price.1 := by omega
  have same := orig.2 _ feasible ⟨Nat.le_of_lt cheaper,Nat.le_refl _⟩
  exact (Nat.ne_of_lt cheaper (congrArg Prod.fst same)).elim

theorem witness (wide : 0 < q.task.width) (small : q.task.source.length ≤ 131072)
    (hit : x ∈ solve q) :
    Fuse.Good q x.tokens ∧ Fuse.fee q x.tokens = (x.price.1/8,x.price.2) := by
  have real := (valid wide).valid x hit
  refine ⟨⟨real.1,real.2.2.2.1.required_le,normal wide small hit⟩,?_⟩
  rw [(machine q).projection q.task.work.sound wide real,cost]
  exact Prod.ext (Deferred.projected q (q.task.work.sound _ real.1)).symm rfl

end RCompress.Zstd.Backward.Deferred.Reduce
