import RCompress.Algorithms.FeasibleRows

namespace RCompress.Deflate.Describe.Number.Cut

def proposals (p : Prices) (w : Nat) (seed : Bool) (n t : Nat) :=
  ((take p w seed n t).map fun l => l.solve p w n).filter (fun c => decide (Legal p w seed n c))

def menu (p : Prices) (w : Nat) (seed : Bool) (n : Nat) :=
  if Range p w n then
    if skip p n then [pureLong n] else pureLong n :: proposals p w seed n (n/138)
  else proposals p w seed n 0

def rate (p : Prices) (w : Nat) (seed : Bool) (n : Nat) :=
  ((menu p w seed n).minOn? (bill p w)).map (bill p w)

theorem proposals_eq (p : Prices) (w : Nat) (seed : Bool) (n t : Nat) :
    proposals p w seed n t = Number.proposals p w seed n t := by
  let k := (n-11*t)/3+1
  let ls := lanes p w seed n t
  let rejected := (ls.drop k).map (fun l => l.solve p w n)
  have empty : rejected.filter (fun c => decide (Legal p w seed n c)) = [] := by
    apply List.filter_eq_nil_iff.mpr
    intro x mem
    obtain ⟨l,hit,rfl⟩ := List.mem_map.mp mem
    exact fun yes => missing hit (of_decide_eq_true yes)
  unfold rejected ls at empty
  conv =>
    rhs
    rw [Number.proposals,← List.take_append_drop k (lanes p w seed n t),List.map_append,List.filter_append,empty,
      List.append_nil]
  rfl

theorem menu_eq (p : Prices) (w : Nat) (seed : Bool) (n : Nat) :
    menu p w seed n = Number.menu p w seed n := by
  simp only [menu,Number.menu,proposals_eq]

theorem rate_eq (p : Prices) (w : Nat) (seed : Bool) (n : Nat) :
    rate p w seed n = Number.rate p w seed n := by
  rw [rate,menu_eq];rfl

end RCompress.Deflate.Describe.Number.Cut
