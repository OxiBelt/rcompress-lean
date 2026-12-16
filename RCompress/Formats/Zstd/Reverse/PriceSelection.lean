import RCompress.Formats.Zstd.Reverse.PricePlanner
import RCompress.Formats.Zstd.Reverse.GroupedPlanner

namespace RCompress.Zstd.Backward.Deferred.Reduce
open LZ Wave Wave.Joint

def groupedKey (d : Nat) (s : Reduce.State) :=
  let header := Route.baseKey ⟨s.base,[]⟩
  Route.add header (address d s.key)

def planned (cut : Nat) (q : Search.Query) :=
  Grouped.plan (groupedKey q.task.work.cap) cut (machine q).tariff q.task.work

def paths (cut : Nat) (q : Search.Query) :=
  Project.prune (Fuse.fee q) ((planned cut q).map (·.tokens))

theorem same_paths (cut : Nat) (q : Search.Query) : paths cut q = select q := by
  rw [paths,planned,Grouped.plan_eq]
  rfl

def grouped (cut : Nat) : Fuse.Planner where
  plans := paths cut
  good ok hit := by
    rw [same_paths] at hit
    exact planner.good ok hit
  exact := by
    intro q p ok
    rw [same_paths]
    exact exact_prices ok

theorem address_ok {q : Search.Query} {x : Reduce.Row} (wide : 0 < q.task.width)
    (hit : x ∈ solve q) :
    let d := q.task.work.cap
    let s := x.code.state.key
    read d (address d s) = s ∧ address d s < 2^54 := by
  obtain ⟨inside,code,_,prog,_⟩ := (valid wide).valid x hit
  have eq := (machine q).unique.mp code
  rw [eq,machine,shape]
  have limit : q.task.work.cap ≤ 131071 := Nat.min_le_left ..
  exact Reduce.exact limit (sim _).canonical (valid_input (q.task.work.sound _ inside) prog.required_le)

theorem equivalent {r : Joined.Request} {p : Price} (cut : Nat)
    (wide : 0 < r.width) (small : r.source.length ≤ 131072) :
    p ∈ (Fuse.Wire.options (grouped cut) (Search.Wire.fresh r)).map (Fuse.Wire.framed r) ↔
      p ∈ (Deferred.batch r).map (Fuse.Wire.framed r) :=
  (Fuse.Wire.price_iff wide small Search.baseline).trans
    (Fuse.Wire.price_iff wide small Search.baseline).symm

end RCompress.Zstd.Backward.Deferred.Reduce
