import RCompress.Cost.ClientGap

namespace RCompress.Brotli.Common.Client
open Retention Resize

def allowance (x : Client) (d : Nat) :=
  min (x.budget.credit d) (size x.cap-size x.initial)

def legal (x : Client) (d c : Nat) :=
  c ≤ x.allowance d ∧ (Gap x.initial c ∨ (c = x.budget.credit d ∧ x.budget.plateau d))

variable {d c j : Nat} {x : Client}

theorem yes_word (on : x.budget.movable) : x.budget.words ≠ .absent := by
  intro no
  simp [Budget.movable,no,Words.movable] at on

theorem plain (ok : x.Valid d) (off : x.noWords) :
    x.Has d c ↔ c ≤ d-x.budget.retained := by
  have no : x.budget.words = .absent := of_decide_eq_true off
  have room := ok.2.2.2.2.1
  constructor
  · rintro ⟨_,small,_,_,_,seed,_⟩;omega
  · intro bound;exact ⟨_,existing ok (by omega) (by omega) (.inr no)⟩

theorem can_move (word : ¬ x.noWords) (positive : 0 < c)
    (yes : x.Has d c) : x.budget.movable := by
  cases flag : x.budget.movable with
  | true => rfl
  | false =>
    obtain ⟨_,fit⟩ := yes
    have keep := fixed_lower flag fit.2.2.2
    have base : x.budget.base d = d := by
      cases eq : x.budget.words <;> simp [noWords,Budget.base,eq] at word ⊢
    have := fit.1
    omega

theorem constraint (ok : x.Valid d) (on : x.budget.movable) (yes : x.Has d c) :
    x.legal d c := by
  obtain ⟨j,le,lo,cap,fit⟩ := yes
  have ordered := (Retention.compare (Nat.le_trans ok.1 ok.2.1)).mpr cap
  obtain ⟨rise,limit,kept⟩ := (Retention.feasible ok.2.2.2 on).mp
    ⟨Nat.sub_le ..,fit⟩
  have bound := Retention.range x.budget d
  refine ⟨by unfold allowance;omega,?_⟩
  by_cases exact : size j = size x.initial + c
  · exact .inl (rigid ok.1 lo exact)
  · exact .inr ⟨by omega,limit.resolve_left (by omega)⟩

theorem solution (ok : x.Valid d) (on : x.budget.movable) (yes : x.legal d c) :
    x.Feasible d c (exponent (size x.initial+c)) := by
  obtain ⟨cap,form⟩ := yes
  rw [allowance,Nat.le_min] at cap
  have room := (Retention.compare (Nat.le_trans ok.1 ok.2.1)).mpr ok.2.1
  have limit := Retention.range x.budget d
  have enough := rounded (size x.initial+c)
  refine ⟨by omega,Nat.le_max_left ..,?_,?_⟩
  · exact (le_size (Nat.le_trans ok.1 ok.2.1)).mp (by omega)
  · refine ((Retention.feasible ok.2.2.2 on).mpr ⟨by omega,?_,?_⟩).2
    · rcases form with exact|sat
      · have := (unchanged ok.1).mp exact
        exact .inl (by omega)
      · exact .inr sat.2
    · rcases form with exact|sat
      · have := (unchanged ok.1).mp exact
        omega
      · omega

theorem least (ok : x.Valid d) (has : x.Has d c) :
    x.Feasible d c (x.choose c) ∧ ∀ j, x.Feasible d c j → x.choose c ≤ j := by
  refine ⟨?_,fun _ => minimum⟩
  rw [choose]
  split
  next plain =>
    obtain ⟨_,le,_,_,_,needed,_⟩ := has
    exact existing ok le needed (plain.imp_right of_decide_eq_true)
  next move =>
    have on := can_move (fun h => move (.inr h))
      (Nat.pos_of_ne_zero (fun h => move (.inl h))) has
    exact solution ok on (constraint ok on has)

end RCompress.Brotli.Common.Client
