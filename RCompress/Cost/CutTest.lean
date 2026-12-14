import RCompress.Cost.ClientChoice

namespace RCompress.Brotli.Common

/-- Positive cuts below the bound and at the bound can have
    different exact-gap constraints. A zero cut is always feasible. -/
structure Test where
  cap : Nat
  interior : Anchor
  edge : Anchor
  deriving Repr, DecidableEq, BEq, Inhabited

def Test.atCut (x : Test) (c : Nat) :=
  if c = x.cap then x.edge else x.interior

def Test.admit (x : Test) (c : Nat) : Bool :=
  c == 0 || (c ≤ x.cap && (x.atCut c).accepts c)

theorem Test.positive (x : Test) {c : Nat} (pos : 0 < c) :
    x.admit c = true ↔ c ≤ x.cap ∧ (x.atCut c).accepts c := by
  simp [admit,Nat.ne_of_gt pos]

namespace Client
open Retention

def test (x : Client) (d : Nat) : Test :=
  if x.noWords then ⟨d-x.budget.retained,.free,.free⟩
  else if x.budget.movable then
    let cap := x.allowance d
    let rigid := Anchor.atLevel x.initial
    let last := if x.budget.plateau d && cap == x.budget.credit d then Anchor.free else rigid
    ⟨cap,rigid,last⟩
  else ⟨0,.blocked,.blocked⟩

variable {x : Client} {d c : Nat}

theorem test_upper (x : Client) (d : Nat) : (x.test d).cap ≤ d := by
  have bound := Retention.range x.budget d
  unfold test allowance
  repeat' split
  all_goals dsimp only;omega

theorem truth (ok : x.Valid d) :
    (x.test d).admit c = true ↔ x.Has d c := by
  by_cases zeroCost : c = 0
  · subst c;exact iff_of_true rfl (zero ok)
  have pos : 0 < c := Nat.pos_of_ne_zero zeroCost
  rw [Test.positive _ pos,test]
  split
  next simple =>
    rw [plain ok simple]
    simp only [Test.atCut,ite_self,Anchor.accepts,and_true]
  next required =>
    split
    next on =>
      have law : x.Has d c ↔ x.legal d c :=
        ⟨constraint ok on,fun yes => ⟨_,solution ok on yes⟩⟩
      have limit : x.allowance d ≤ x.budget.credit d := Nat.min_le_left ..
      rw [law,legal]
      dsimp only [Test.atCut]
      refine and_congr_right fun le => ?_
      by_cases exact : Gap x.initial c
      · have yes := (decide_gap pos).mpr exact
        repeat' split
        all_goals simp [Anchor.accepts,yes,exact]
      · have no : regular x.initial c = false := Bool.eq_false_iff.mpr (mt (decide_gap pos).mp exact)
        repeat' split
        all_goals simp [Anchor.accepts,no,exact] <;> grind
    next off =>
      exact iff_of_false (fun h => zeroCost (Nat.eq_zero_of_le_zero h.1))
        (fun has => off (can_move required pos has))

end Client
end RCompress.Brotli.Common
