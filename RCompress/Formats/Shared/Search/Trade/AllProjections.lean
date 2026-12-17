import RCompress.Formats.Shared.Search.Trade.FamilyAlternatives

namespace RCompress.Shared.Search.Trade
open Brotli Share

def forest (ts : Tariffs) (js : List Job) : List Family → Space
  | [] => empty
  | f::fs => .series (family (ts f) (members js f)) (forest ts js fs)

def program (ts : Tariffs) (js : List Job) := forest ts js (families js)

theorem models (ts : Tariffs) (js : List Job) (fs : List Family) :
    Models (forest ts js fs) (fs.flatMap (members js))
      (fun sel => totalCost ts js sel fs) := by
  induction fs with
  | nil => exact nilModel
  | cons f fs ih =>
    rw [forest,List.flatMap_cons]
    exact series (modelFamily (ts f) (members js f)) ih

theorem realizes (ts : Tariffs) (js : List Job) :
    Models (program ts js) ((families js).flatMap (members js)) (measure ts js) :=
  models ts js (families js)

theorem uniqueJobs (ts : Array Transform) : (jobs ts).Nodup := by
  have h := List.pairwise_map.mp (unique ts)
  exact h.imp (fun ne eq => ne (congrArg Job.shape eq))

theorem disjoint {js : List Job} (ok : js.Nodup) :
    ((families js).flatMap (members js)).Nodup := by
  apply List.pairwise_flatMap.mpr
  have once : (families js).Nodup := distinct _
  refine ⟨fun f _ => List.Pairwise.filter _ ok,?_⟩
  apply once.imp
  intro a b diff x left y right e
  subst y
  exact diff ((byKey.mp left).2.symm.trans (byKey.mp right).2)

theorem exactlyOnce {ts : Tariffs} {js : List Job} {p : Point} (ok : js.Nodup)
    (present : (program ts js).Has p) :
    (p.route.map Prod.fst).Nodup ∧ (∀ j, j ∈ p.route.map Prod.fst ↔ j ∈ js) ∧
    p.route.length = js.length := by
  have eq := (realizes ts js).order p present
  have len := congrArg List.length eq
  rw [List.length_map,List.length_flatMap,sizeOnce] at len
  rw [eq]
  exact ⟨disjoint ok,fun _ => collect,len⟩

end RCompress.Shared.Search.Trade
