import RCompress.Algorithms.RepeatBins
import RCompress.Formats.Zstd.GroupStream

namespace RCompress.Zstd.DP
open RCompress.Zstd.Seq

def shortcut (row : Row) (q : Request) : Option Label :=
  match row.labels with
  | [x] =>
    if Forced x.state q then some x else none
  | _ => none

def step (price : Nat → Nat) (row : Row) (q : Request) : Row :=
  match shortcut row q with
  | some x => jump price row.base x q
  | none => routeRow price row q

theorem shortcut_iff {row : Row} {q : Request} {x : Label} :
    shortcut row q = some x ↔
    row.labels = [x] ∧ Forced x.state q := by
  rw [shortcut]
  split
  next y eq =>
    split
    next ok => simp [eq];grind
    next no => simp [eq];grind
  next no => grind

theorem step_eq {row : Row} (price : Nat → Nat) (ok : Coherent row) (q : Request) :
    step price row q = advance price row q := by
  rw [step]
  split
  next x hit =>
    obtain ⟨eq,only⟩ := shortcut_iff.mp hit
    have mem := ok.2 x (by rw [eq];simp)
    cases row with
    | mk base labels =>
      change labels = [x] at eq
      subst labels
      exact jump_eq price base x q mem only
  next => exact routed price ok q

def fast (row : Row) : List Request → Row
  | [] => row
  | q :: qs =>
    let price := if qs = [] then Nat.log2 else firstPrice
    fast (step price row q) qs

theorem fast_eq {row : Row} (ok : Coherent row) (qs : List Request) :
    fast row qs = weighted row qs := by
  induction qs generalizing row with
  | nil => rfl
  | cons q qs ih => rw [fast,weighted,step_eq _ ok,ih (advance_coherent ..)]

def best (r : Repeats) (ds : List Request) (t : Repeats) : Option (List Nat) :=
  (select (fast (start r) ds).labels t).map fun x => x.rev.reverse

theorem best_eq (r : Repeats) (ds : List Request) (t : Repeats) :
    best r ds t = bestValues r ds t := by
  rw [best,fast_eq (start_coherent r),bestValues]

def retune (r : Repeats) (qs : List Sequence) : Option (List Sequence) := do
  let (ds,t) ← requests r qs
  let vs ← best r ds t
  return retag qs vs

theorem retune_eq (r : Repeats) (qs : List Sequence) :
    retune r qs = rewrite r qs := by
  simp only [retune,best_eq,rewrite]

end RCompress.Zstd.DP

namespace RCompress.Zstd.Group

def routedOffer (src : Source) (old : Tracks) (xs : Bytes) : Offer :=
  let ts := src.tokens xs
  let qs := groups 0 ts
  let values := (DP.retune old.repeats qs).getD qs
  ⟨Literals.store (pool ts) ++ pack values,
    ⟨endpoint old.repeats qs,old.tree,tables old.tables qs⟩⟩

theorem routed_eq (src : Source) : routedOffer src = propose src true := by
  funext old xs
  simp [routedOffer,DP.retune_eq,propose,optimize]

def routed (src : Source) : Engine where
  propose := routedOffer src
  correct := by rw [routed_eq];exact propose_ok src true

theorem routed_engine (src : Source) : routed src = engine src true := by
  unfold routed engine
  congr 1
  exact routed_eq src

theorem same_wire (src : Source) (b : Nat) (xs : Bytes) :
    frame (routed src) b xs = frame (engine src true) b xs := by rw [routed_engine]

end RCompress.Zstd.Group
