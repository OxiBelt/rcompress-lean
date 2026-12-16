import RCompress.Formats.Deflate.Learned.LearnedFeeIndex

namespace RCompress.Deflate.Learned.Census
open LZ Wave Wave.Joint

def code (b : Model) (ts : List Token) (live : Bool) : Probe.Input (groups ts).length
  | none => live
  | some i => decide (0 < amount b ((groups ts).get i))

def expand (b : Model) (ts : List Token) (w cap i n : Nat) (fetch : Lookup Unit Unit)
    (policy : Probe.Tree (groups ts).length) :=
  let prices := cached b ts
  let active := policy.run (code b ts (!(fetch (i+n)).isEmpty))
  ts.flatMap fun t =>
    let j := (groups ts).idxOf (field t)
    if h : j < (groups ts).length then
      if active ⟨j,h⟩ then Quote.offer prices w cap i fetch t else []
    else []

theorem refine (b : Model) (ts : List Token) (w cap i n : Nat) (fetch : Lookup Unit Unit)
    {policy : Probe.Tree (groups ts).length} (ok : policy.Exact) (same : ∀ u ∈ ts, u.size = n) :
    expand b ts w cap i n fetch policy = ts.flatMap (Quote.offer (cached b ts) w cap i fetch) := by
  simp only [expand,List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  intro t seen
  have present : field t ∈ groups ts := group_iff.mpr ⟨t,seen,rfl⟩
  have lt := List.idxOf_lt_length_iff.mpr present
  rw [dite_eq_left lt,ok]
  simp only [Probe.output,code,List.get_eq_getElem,List.getElem_idxOf lt]
  split
  · rfl
  next falseFlag =>
    rw [Quote.offer,hit b seen,same t seen]
    cases valid : Joint.fits cap t
    · rfl
    · cases h : (fetch (i+n)).isEmpty <;> by_cases active : 0 < amount b (field t)
      all_goals simp [h,active] at falseFlag ⊢
      all_goals simp_all

theorem proposals_eq (b : Model) (ts : List Token) (i n : Nat) (r : Request)
    (fetch : Lookup Unit Unit) {policy : Probe.Tree (groups ts).length}
    (ok : policy.Exact) (same : ∀ u ∈ ts, u.size = n)
    (admitted : ts ⊆ r.work.restricted.edges i) :
    expand b ts r.width r.work.cap i n fetch policy =
      ts.flatMap (proposals (guardTariff b r) r.width r.work.cap i fetch) := by
  rw [refine _ _ _ _ _ _ _ ok same,materialize b .widths _ _ _ fetch
    (fun _ h => Quote.edge (admitted h)),List.flatMap_def,List.flatMap_def]
  apply congrArg List.flatten
  apply List.map_congr_left
  exact fun _ h => Quote.one b .widths r _ (Quote.edge (admitted h))

end RCompress.Deflate.Learned.Census
