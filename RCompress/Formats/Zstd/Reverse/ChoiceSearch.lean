import RCompress.Formats.Zstd.Reverse.ChoiceOracle
import RCompress.Formats.Zstd.Joint.ResidualFilter

namespace RCompress.Zstd.Backward.Search
open LZ Wave Wave.Joint

structure Solver where
  fine : Query → List AnswerRow
  answer : ∀ {r : Query}, 0 < r.task.width → r.task.source.length ≤ 131072 →
    Answer r.engine r.task.work.routes r.task.width r.task.work.cap (fine r)

def baseline : Solver where
  fine r := r.task.work.solve r.engine
  answer wide _ := Work.valid _ _ wide

namespace Solver

def solve (s : Solver) (r : Query) := chosen (s.fine r)

variable (s : Solver) {r : Query} {p : Price} {x : AnswerRow}

theorem full (wide : 0 < r.task.width) (small : r.task.source.length ≤ 131072)
    (all : r.task.work.Full) :
    Answer r.engine r.task.work.domain r.task.width r.task.work.cap (s.fine r) :=
  Joined.Stored.Compact.global all (s.answer wide small)

theorem exact (wide : 0 < r.task.width) (small : r.task.source.length ≤ 131072)
    (all : r.task.work.Full) :
    p ∈ (s.solve r).map Search.view ↔ p ∈ Product.reference r :=
  (Search.optimal (fun _ h => h) small (s.full wide small all)).trans Product.exact.symm

theorem restricted (wide : 0 < r.task.width) (small : r.task.source.length ≤ 131072) :
    p ∈ (s.solve r).map Search.view ↔ Project.Minimal (Physical r r.task.work.routes) p :=
  Search.optimal r.task.work.sound small (s.answer wide small)

theorem equivalent (other : Solver) (wide : 0 < r.task.width)
    (small : r.task.source.length ≤ 131072) :
    p ∈ (s.solve r).map Search.view ↔ p ∈ (other.solve r).map Search.view :=
  (s.restricted wide small).trans (other.restricted wide small).symm

theorem result (wide : 0 < r.task.width) (small : r.task.source.length ≤ 131072)
    (hit : x ∈ s.solve r) (old : Tracks) :
    (offer old r x).Sound {old with repeats := r.start} r.task.source ∧
    (payload x).length = (Search.view x).1 ∧
    x.run r.task.width r.task.work.cap [] = some r.task.source :=
  delivery ((s.answer wide small).valid _ (selected hit)) r.task.work.sound small old

theorem length (wide : 0 < r.task.width) (small : r.task.source.length ≤ 131072) :
    (s.solve r).length ≤ r.task.source.length+1 :=
  Nat.le_trans (Preference.length ..) ((s.answer wide small).size r.task.work.sound)

end Solver
end RCompress.Zstd.Backward.Search
