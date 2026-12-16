import RCompress.Formats.Zstd.Reverse.MergeFrontier
import RCompress.Algorithms.Waves.DirectPaths

namespace RCompress.Zstd.Backward.Fuse
open LZ Wave Wave.Joint

def Visited (g : Graph) : Nat → List Token → Prop
  | _,[] => True
  | i,.lit _::ts => Visited g (i+1) ts
  | i,.copy d n::ts => i-d ∈ g.visits i ∧ Visited g (i+n) ts

variable {ts us : List Token} {g : Graph} {i : Nat}

theorem route : g.Route i ts ↔ Parse g.limits g.input i ts ∧ Visited g i ts := by
  induction ts generalizing i with
  | nil => exact ⟨fun h => ⟨parse_nil.mpr h,trivial⟩,fun h => parse_nil.mp h.1⟩
  | cons t ts ih =>
    cases t <;>
      simp only [Graph.Route,Graph.Allowed,parse_cons,Visited,Token.size,ih] <;>
      grind

theorem Coalesces.visits (merge : Coalesces ts us) (old : Visited g i ts) : Visited g i us := by
  induction merge generalizing i with
  | nil => trivial
  | push t _ ih =>
    cases t with
    | lit => exact ih old
    | copy => exact ⟨old.1,ih old.2⟩
  | @join ts us d x y _ ih =>
    have later := (ih old.2).2
    rw [Nat.add_assoc] at later
    exact ⟨old.1,later⟩

theorem Coalesces.graph {j : Work} (merge : Coalesces ts us) (old : j.routes ts)
    (small : j.source.length ≤ j.limits.maxLength) : j.routes us := by
  apply route.mpr
  exact ⟨(parse_initial ..).mpr (merge.expands (j.sound _ old) small),
    merge.visits (route.mp old).2⟩

theorem bounded {r : Joined.Request} (fit : r.source.length ≤ 131072) : Closed r.work.routes :=
  fun ts hit => (related ts).graph hit fit

theorem clipped {j : Work} (fit : j.source.length ≤ j.limits.maxLength) :
    Closed (j.restricted.Route j.history.length) := by
  intro ts hit
  obtain ⟨path,room⟩ := HistoryGraph.route.mp hit
  exact HistoryGraph.route.mpr ⟨(related ts).graph (j := j) path fit,
    by rw [(related ts).required];exact room⟩

theorem restricted {r : Search.Query} {p : Price} (fit : r.task.source.length ≤ 131072)
    (diff : r.start.first ≠ r.start.second) (wide : 0 < r.task.width) (s : Search.Solver) :
    p ∈ (s.solve r).map Search.view ↔ Project.Minimal (DirectPrice r r.task.work.routes) p :=
  (s.restricted wide fit).trans (frontier r.task.work.sound (bounded fit) fit diff)

end RCompress.Zstd.Backward.Fuse
