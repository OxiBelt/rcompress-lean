import RCompress.Formats.Brotli.BudgetFold

namespace RCompress.Brotli.Retention
open Resize

def Budget.request (p : Budget) (a d b : Nat) :=
  match p.words with
  | .absent => p.retained
  | .one slack => d-min (b-a) slack
  | .varied _ => d-(b-a)

def Budget.least (p : Budget) (a d b : Nat) : Option Nat :=
  let k := p.request a d b
  if k ≤ d ∧ p.Fits a d b k then some k else none

variable {p : Budget} {a d b k : Nat} {ss : List Site}

theorem request (valid : k ≤ d) (ok : p.Fits a d b k) :
    let l := p.request a d b
    l ≤ k ∧ p.Fits a d b l ∧ (p.words ≠ .absent → l = k) := by
  cases eq : p.words <;>
    simp only [Budget.Fits,eq,Words.Fits,Budget.request] at ok ⊢
  all_goals cases flag : p.fixed <;> simp [flag] at ok ⊢ <;> omega

theorem least_iff :
    p.least a d b = some k ↔ k ≤ d ∧ p.Fits a d b k ∧
      ∀ j, j ≤ d → p.Fits a d b j → k ≤ j := by
  unfold Budget.least
  dsimp only
  constructor
  · split
    next good =>
      intro eq
      cases eq
      exact ⟨good.1,good.2,fun _ valid ok => (request valid ok).1⟩
    next => intro h;contradiction
  · rintro ⟨small,ok,minimal⟩
    obtain ⟨less,yes,_⟩ := request small ok
    have low := Nat.le_trans less small
    rw [ite_eq_left (And.intro low yes),Nat.le_antisymm less (minimal _ low yes)]

theorem selected :
    (collect a d ss).least a d b = some k ↔ Preserves a d b k ss ∧
      ∀ j, Preserves a d b j ss → k ≤ j := by
  simp only [least_iff,exact,and_imp,and_assoc]

theorem possible :
    ((collect a d ss).least a d b).isSome = true ↔ ∃ k, Preserves a d b k ss := by
  rw [Option.isSome_iff_exists]
  constructor
  · rintro ⟨_,ok⟩;exact ⟨_,(selected.mp ok).1⟩
  · rintro ⟨_,yes⟩
    obtain ⟨small,ok⟩ := exact.mp yes
    obtain ⟨le,good,_⟩ := request small ok
    refine ⟨(collect a d ss).request a d b,?_⟩
    exact least_iff.mpr ⟨Nat.le_trans le small,good,fun _ cap valid => (request cap valid).1⟩

theorem forced (yes : Preserves a d b k ss)
    (word : (collect a d ss).words ≠ .absent) : (collect a d ss).least a d b = some k := by
  obtain ⟨cap,fit⟩ := exact.mp yes
  have eq := (request cap fit).2.2 word
  exact least_iff.mpr ⟨cap,fit,fun _ small ok => eq ▸ (request small ok).1⟩

theorem cheapest (yes : Preserves a d b k ss)
    (plain : (collect a d ss).words = .absent) :
    (collect a d ss).least a d b = some (collect a d ss).retained := by
  obtain ⟨cap,fit⟩ := exact.mp yes
  have ok := (request cap fit).2.1
  rw [Budget.request,plain] at ok
  exact least_iff.mpr ⟨Nat.le_trans fit.2.1 cap,ok,fun _ _ h => h.2.1⟩

end RCompress.Brotli.Retention
