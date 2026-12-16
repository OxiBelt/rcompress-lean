import RCompress.Formats.Zstd.Templates.Schedule.Robust.RegretCases

namespace RCompress.Zstd.Templates.Schedule
open Huffman

namespace Robust

def fallback (s : State) (js : List Job) : Report :=
  let f := benefit s js
  ⟨witness s js none,value s js,f (peak f)⟩

def constrained (s : State) (js : List Job) (extra : Nat) :=
  if extraPrice (benefit s js) ≤ extra then decideBatch s js else fallback s js

structure Restricted (s : State) (js : List Job) (extra : Nat) (q : Report) : Prop where
  run : Route s js q.marks q.cost
  price : q.cost ≤ value s js+extra
  future : Within s js q.marks q.cost q.risk
  best : ∀ ms n r, Route s js ms n → n ≤ value s js+extra → Within s js ms n r → q.risk ≤ r

theorem cannot (s : State) (js : List Job) {extra : Nat}
    (no : ¬ extraPrice (benefit s js) ≤ extra) {ms : List Mark} {n r : Nat}
    (path : Route s js ms n) (low : n ≤ value s js+extra)
    (future : Within s js ms n r) : (fallback s js).risk ≤ r := by
  let f := benefit s js
  have infeasible : extra < premium f := by
    change ¬ extraPrice f ≤ extra at no
    unfold extraPrice at no
    split at no <;> omega
  have miss : exitState s ms ≠ peak f := by
    intro same
    have := benefitBound path
    rw [same] at this
    unfold premium at infeasible
    change value s js+credit (peak f) ≤ n+f (peak f) at this
    omega
  have claim := (estimate_iff.mpr future).2 (peak f) miss
  have origin := (optimalAt _ _).2 _ _ path
  change f (peak f) ≤ r
  change n+f (peak f) ≤ _ at claim
  omega

theorem restrict (s : State) (js : List Job) (extra : Nat) :
    Restricted s js extra (constrained s js extra) := by
  rw [constrained]
  split
  next yes =>
    have q := minimax s js
    refine ⟨q.1,?_,q.2.1,fun _ _ _ h _ g => q.2.2 _ _ _ h g⟩
    rw [decision]
    exact Nat.add_le_add_left yes _
  next no =>
    refine ⟨(coldStart s js).1,Nat.le_add_right ..,risk_iff.mpr ?_,
      fun _ _ _ h lim pay => cannot s js no h lim pay⟩
    exact Nat.add_le_add_left (second_le ..) _

end Robust

end RCompress.Zstd.Templates.Schedule
