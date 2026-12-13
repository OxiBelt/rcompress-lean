import RCompress.Algorithms.PhaseDP

namespace RCompress.Zstd.FSE.Sparse.Frontier

def span (n x : Nat) := n.log2 + if x < cutoff n then 0 else 1

theorem span_eq (n x : Nat) : span n x = (putBound n x).length := by
  rw [span,putBound]
  split
  · simp
  split <;> simp

def tick (d : Nat) (e : Demand) (a : Label) (k : Nat) : Label :=
  if k = 0 then
    if a.total = 0 then a else
    let delta := if a.run = 0 then span (a.total+1) 1 + 2 else if a.run = 3 then 2 else 0
    ⟨0::a.tags,a.total,next a.run,delta+a.head,a.body⟩
  else
    let x := count d k
    let t := x.natAbs + a.total
    ⟨k::a.tags,t,0,span (t+1) (x+1).toNat + a.head,e.uses*min d k+a.body⟩

theorem tick_eq (d : Nat) (e : Demand) (a : Label) : tick d e a = extend d e a := by
  funext k
  simp only [tick,extend,toll,span_eq]

def gate (d r u : Nat) :=
  ((List.range (2^d+1)).map (fun m => decide (viable d r u m))).toArray

def allowedMass (screen : Array Bool) (a : Label) := screen[a.total]?.getD false

theorem gate_eq (d r u : Nat) (a : Label) :
    allowedMass (gate d r u) a = (decide (a.total ≤ 2^d) && decide (viable d r u a.total)) := by
  by_cases fits : a.total ≤ 2^d
  · have live : a.total < 2^d+1 := by omega
    simp [allowedMass,gate,List.getElem?_range live,fits]
  · have missing : (List.range (2^d+1))[a.total]? = none :=
      List.getElem?_eq_none (by rw [List.length_range];omega)
    simp [allowedMass,gate,missing,fits]

def propose (d r u : Nat) (e : Demand) (row : List Label) :=
  let options := choices d e
  let screen := gate d r u
  let raw := row.flatMap fun x => (options.map (tick d e x)).filter (allowedMass screen)
  compact d raw

theorem propose_eq (d r u : Nat) (e : Demand) (row : List Label) :
    propose d r u e row = compact d (eligible d r u e row) := by
  have filter : allowedMass (gate d r u) =
      (fun a => decide (a.total ≤ 2^d) && decide (viable d r u a.total)) := funext (gate_eq d r u)
  simp only [propose,eligible,candidates,tick_eq,filter,List.filter_filter,List.filter_flatMap,Bool.and_comm]

/-- Fuse generation, feasibility checks and antichain insertion. -/
def merge (d r u : Nat) (e : Demand) (row : List Label) :=
  let options := choices d e
  let screen := gate d r u
  let start := Array.replicate (4*(2^d+1)) ([] : List Label)
  let groups := row.foldl (fun a x => options.foldl (fun acc k =>
    let y := tick d e x k
    if allowedMass screen y then put acc y else acc) a) start
  groups.toList.flatten

theorem merge_eq (d r u : Nat) (e : Demand) (row : List Label) :
    merge d r u e row = propose d r u e row := by
  simp only [merge,propose,compact,index,List.foldl_flatMap,List.foldl_filter,List.foldl_map]

def fast (d r u : Nat) : List Demand → List Label
  | [] => [assess d [] []]
  | e::ev => merge d r u e (fast d (r+1) (u+e.required.toNat) ev)

theorem fast_eq (d r u : Nat) (ev : List Demand) : fast d r u ev = search d r u ev := by
  induction ev generalizing r u with
  | nil => rfl
  | cons e ev ih => rw [fast,search,merge_eq,propose_eq,ih]

def best (d : Nat) (ev : List Demand) :=
  ((fast d 0 0 ev).filter (·.total == 2^d)).minOn? (Label.price d)

theorem best_eq (d : Nat) (ev : List Demand) : best d ev = answer d ev := by
  rw [best,answer,fast_eq]

end RCompress.Zstd.FSE.Sparse.Frontier
