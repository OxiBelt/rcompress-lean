import RCompress.Formats.Zstd.Templates.Schedule.Robust.MinimaxCost

namespace RCompress.Zstd.Templates.Schedule
open Huffman

namespace Robust

def target (f : State → Nat) : State :=
  if protect f < f (peak f) then peak f else none

def extraPrice (f : State → Nat) :=
  if protect f < f (peak f) then premium f else 0

def robust (s : State) (js : List Job) :=
  witness s js (target (benefit s js))

def paid (s : State) (js : List Job) := value s js+extraPrice (benefit s js)

/-- Regret is over *all* suffixes. Competition is over *all*
    admissible route certificates, including nonoptimal prefixes. -/
def Minimax (s : State) (js : List Job) (ms : List Mark) (n r : Nat) :=
  Route s js ms n ∧ Within s js ms n r ∧
  ∀ alt k q, Route s js alt k → Within s js alt k q → r ≤ q

theorem design (s : State) (js : List Job) :
    Minimax s js (robust s js) (paid s js) (allowance (benefit s js)) := by
  let f := benefit s js
  let u := peak f
  refine ⟨?_,?_,fun _ _ _ path price => floorPrice path price⟩
  · change Route s js (witness s js (target f)) (value s js+extraPrice f)
    by_cases yes : protect f < f u
    · rw [target,extraPrice,ite_eq_left yes,ite_eq_left yes]
      have pos : 0 < f u := by omega
      obtain ⟨_,n,run,eq⟩ := reached (witnessed s js u) pos
      have fee : n = value s js+premium f := by
        change n+f u = value s js+credit u at eq
        change n = value s js+(credit u-f u)
        have low := (optimalAt _ _).2 _ _ run
        omega
      rw [← fee]
      exact run
    · rw [target,extraPrice,ite_eq_right yes,ite_eq_right yes,Nat.add_zero]
      exact (coldStart s js).1
  · apply risk_iff.mpr
    change value s js+extraPrice f+second f (exitState s (witness s js (target f))) ≤
      value s js+allowance f
    by_cases yes : protect f < f u
    · rw [target,extraPrice,ite_eq_left yes,ite_eq_left yes]
      have e := (reached (witnessed s js u) (by change 0 < f u;omega)).1
      change exitState s (witness s js (peak f)) = peak f at e
      rw [e,allowance,Nat.min_eq_right (Nat.le_of_lt yes),protect,Nat.add_assoc]
      exact Nat.le_refl _
    · rw [extraPrice,ite_eq_right yes,Nat.add_zero,allowance,Nat.min_eq_left (by exact Nat.le_of_not_gt yes)]
      exact Nat.add_le_add_left (second_le ..) _

end Robust

end RCompress.Zstd.Templates.Schedule
