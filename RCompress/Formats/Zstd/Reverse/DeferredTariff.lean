import RCompress.Formats.Zstd.Reverse.DeferredState
import RCompress.Formats.Zstd.Reverse.DeferredBaseline
import RCompress.Formats.Zstd.Reverse.MergeOracle

namespace RCompress.Zstd.Backward.Deferred
open LZ Wave Wave.Joint RCompress.Zstd.Joined.Stored

def machine (q : Search.Query) :=
  engine (Wave.Alphabet.single q.task.source) q.task.source.length q.start

abbrev Row := Solution State Unit

def view (x : Row) : Price := (x.price.1/8,x.price.2)

variable {ts : List Token} {v h : Bytes} {n : Nat} {q : Search.Query} {x : Row}

theorem computes (u : Bool) (r : Repeats) (legal : Expands Group.limits h ts v)
    (fit : v.length ≤ n) : (engine u n r).cost ts = bill u r ts := by
  have eq := closes u n r ts
  rw [Compact.equivalent u legal fit] at eq
  have same := equation u r ts
  rw [Deferred.finish] at eq
  omega

theorem projected (q : Search.Query) (legal : Expands Group.limits [] ts q.task.source) :
    (machine q).cost ts / 8 = Anchor.quote q.start ts := by
  rw [machine,computes _ _ legal (Nat.le_refl _),Deferred.project _ legal]

theorem size_correct (q : Search.Query) (legal : Expands Group.limits [] ts q.task.source)
    (normal : Anchor.normal ts) (small : q.task.source.length ≤ 131072)
    (diff : q.start.first ≠ q.start.second) :
    (machine q).cost ts / 8 = (Fuse.emit q.start ts).length := by
  rw [projected q legal,(Fuse.real diff legal small).2,Fuse.stable normal]

theorem witness (wide : 0 < q.task.width)
    (real : Real (machine q).tariff q.task.work.routes q.task.width q.task.work.cap x) :
    view x = Fuse.fee q x.tokens ∧ Rebase.required x.tokens ≤ q.task.work.cap ∧
      x.run q.task.width q.task.work.cap [] = some q.task.source := by
  have src := q.task.work.sound _ real.1
  have eq := (machine q).projection q.task.work.sound wide real
  refine ⟨?_,real.2.2.2.1.required_le,(real.execute src).1⟩
  rw [view,eq,projected q src]
  rfl

end RCompress.Zstd.Backward.Deferred
