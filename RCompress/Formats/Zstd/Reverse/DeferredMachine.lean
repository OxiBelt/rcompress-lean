import RCompress.Formats.Zstd.Reverse.DeferredTariff

namespace RCompress.Zstd.Backward.Deferred
open LZ Wave Wave.Joint

def solve (q : Search.Query) := q.task.work.solve (machine q).tariff

def attained (q : Search.Query) (p : Price) :=
  Attained (machine q).tariff q.task.work.routes q.task.width q.task.work.cap p

variable {q : Search.Query} {p : Price} {x : Deferred.Row} {ts : List Token}

theorem valid (wide : 0 < q.task.width) :
    Answer (machine q).tariff q.task.work.routes q.task.width q.task.work.cap (solve q) :=
  q.task.work.valid _ wide

theorem fine (wide : 0 < q.task.width) (hit : x ∈ solve q) :
    q.task.work.routes x.tokens ∧ Post.Scheduled q.task x.tokens x.price.2 ∧
    view x = Fuse.fee q x.tokens ∧ x.run q.task.width q.task.work.cap [] = some q.task.source := by
  have row := (valid wide).valid _ hit
  have ⟨price,_,run⟩ := witness wide row
  exact ⟨row.1,⟨_,row.2.2.2.1,_,row.2.2.2.2⟩,price,run⟩

theorem efficient (wide : 0 < q.task.width) (hit : x ∈ solve q) :
    ∀ p, attained q p → Under p x.price → p = x.price :=
  ((valid wide).exact.mp (List.mem_map.mpr ⟨_,hit,rfl⟩)).2

theorem cost (ok : q.task.work.routes ts) {k : Nat} (legal : Post.Scheduled q.task ts k) :
    attained q ((machine q).cost ts,k) :=
  ⟨ts,ok,(machine q).charges.mpr rfl,legal⟩

theorem count (wide : 0 < q.task.width) : (solve q).length ≤ q.task.source.length + 1 :=
  (valid wide).size q.task.work.sound

theorem no_branches (q : Search.Query) (ts : List Token) :
    ((machine q).tariff.all ts).length = 1 := by rw [Machine.single];rfl

theorem measured (q : Search.Query) : q.task.work.measured (machine q).tariff = solve q :=
  q.task.work.equal _

end RCompress.Zstd.Backward.Deferred
