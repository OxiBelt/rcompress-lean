import RCompress.Algorithms.RepeatFast

namespace RCompress.Zstd.DP

/-- Specialize the three repeat tests to a positive distance.
    Preserve the value order of the independent resolver. -/
def mask (r : Repeats) (l d : Nat) :=
  let endList := [(d+3,Repeats.mk d r.first r.second)]
  let swap : Repeats := ⟨d,r.first,r.third⟩
  let push : Repeats := ⟨d,r.first,r.second⟩
  if d = 0 then aliases r l d
  else if l = 0 then
    let three := if r.first = d+1 then (3,push)::endList else endList
    let two := if r.third = d then (2,push)::three else three
    if r.second = d then (1,swap)::two else two
  else
    let three := if r.third = d then (3,push)::endList else endList
    let two := if r.second = d then (2,swap)::three else three
    if r.first = d then (1,r)::two else two

theorem mask_eq (r : Repeats) (l d : Nat) : mask r l d = aliases r l d := by
  by_cases zero : d = 0
  · rw [mask,ite_eq_left zero]
  have beyond : 3 < d+3 := by omega
  have same : r.first-1 = d ↔ r.first = d+1 := by omega
  by_cases empty : l = 0
  · by_cases prev : r.first > 1
    · by_cases a : r.second = d <;> by_cases b : r.third = d <;> by_cases c : r.first-1 = d <;>
        simp [mask,zero,empty,aliases,resolve,prev,beyond,a,b,c] <;> grind
    · have no : r.first ≠ d+1 := by omega
      by_cases a : r.second = d <;> by_cases b : r.third = d <;>
        simp [mask,zero,empty,aliases,resolve,prev,beyond,a,b,no]
  · by_cases a : r.first = d <;> by_cases b : r.second = d <;> by_cases c : r.third = d <;>
      simp [mask,zero,empty,aliases,resolve,beyond,a,b,c]

/-- Both branches use the specialized alias mask. A filter schedule
    retains five equality scans. The slot schedule fuses the emission
    of mask entries with routing. -/
def maskedStep (slots : Bool) (price : Nat → Nat) (row : Row) (q : Request) : Row :=
  let base := move row.base q.distance
  if slots then
    match shortcut row q with
    | some x => jump price row.base x q
    | none =>
      let bins := row.labels.foldr (fun x v =>
        (mask x.state q.literals q.distance).foldr (fun (a,s) acc =>
          place base (extend price x a s) acc) v) ({} : Bins)
      ⟨base,bins.drain base⟩
  else
    let xs := row.labels.flatMap fun x =>
      (mask x.state q.literals q.distance).map fun (v,s) => extend price x v s
    ⟨base,(envelope base).filterMap (select xs)⟩

theorem masked_eq {row : Row} (slots : Bool) (price : Nat → Nat) (ok : Coherent row) (q : Request) :
    maskedStep slots price row q = advance price row q := by
  cases slots with
  | false => simp [maskedStep,mask_eq,advance,expand]
  | true =>
    rw [← step_eq price ok]
    simp [maskedStep,mask_eq,step,routeRow,scatter]
    rfl

open RCompress.Zstd.Seq

def solve (slots : Bool) (row : Row) : List Request → Row
  | [] => row
  | q::qs =>
    let price := if qs = [] then Nat.log2 else firstPrice
    solve slots (maskedStep slots price row q) qs

theorem solve_eq {row : Row} (slots : Bool) (ok : Coherent row) (qs : List Request) :
    solve slots row qs = weighted row qs := by
  induction qs generalizing row with
  | nil => rfl
  | cons q qs ih => rw [solve,weighted,masked_eq _ _ ok,ih (advance_coherent ..)]

def coded (slots : Bool) (r : Repeats) (qs : List Sequence) : Option (List Sequence) := do
  let (ds,t) ← requests r qs
  let chosen ← select (solve slots (start r) ds).labels t
  return retag qs chosen.rev.reverse

theorem coded_eq (slots : Bool) (r : Repeats) (qs : List Sequence) :
    coded slots r qs = rewrite r qs := by
  simp only [coded,solve_eq _ (start_coherent r),rewrite,bestValues]
  cases requests r qs with
  | none => rfl
  | some z =>
    obtain ⟨ds,t⟩ := z
    simp [Option.bind_map,Function.comp_def]

end RCompress.Zstd.DP

namespace RCompress.Zstd.Group

def maskedOffer (slots : Bool) (src : Source) (old : Tracks) (xs : Bytes) : Offer :=
  let ts := src.tokens xs
  let qs := groups 0 ts
  let values := (DP.coded slots old.repeats qs).getD qs
  ⟨Literals.store (pool ts) ++ pack values,
    ⟨endpoint old.repeats qs,old.tree,tables old.tables qs⟩⟩

theorem offer_eq (slots : Bool) (src : Source) : maskedOffer slots src = propose src true := by
  funext old xs
  simp [maskedOffer,DP.coded_eq,propose,optimize]

def masked (slots : Bool) (src : Source) : Engine where
  propose := maskedOffer slots src
  correct := by rw [offer_eq];exact propose_ok src true

theorem masked_engine (slots : Bool) (src : Source) : masked slots src = engine src true := by
  unfold masked engine
  congr 1
  exact offer_eq slots src

theorem masked_wire (slots : Bool) (src : Source) (b : Nat) (xs : Bytes) :
    frame (masked slots src) b xs = frame (engine src true) b xs := by rw [masked_engine]

end RCompress.Zstd.Group
