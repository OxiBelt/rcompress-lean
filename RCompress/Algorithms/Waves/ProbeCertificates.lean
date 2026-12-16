import RCompress.Algorithms.Waves.JumpPolicy

namespace RCompress.LZ.Wave.Joint.Probe

abbrev Key (n : Nat) := Option (Fin n)
abbrev Input (n : Nat) := Key n → Bool

variable {n : Nat}
def edges (n : Nat) : List (Key n) := (List.finRange n).map some
def output (x : Input n) (i : Fin n) := x none && x (some i)
def Agrees (qs : List (Key n)) (x y : Input n) := ∀ j ∈ qs, x j = y j
def Certificate (x : Input n) (qs : List (Key n)) :=
  ∀ y, Agrees qs x y → output x = output y
def All (qs : List (Key n)) := ∀ i, some i ∈ qs
def Quiet (x : Input n) := ∀ i, x (some i) = false

variable {x : Input n} {qs : List (Key n)}

theorem edge_mem (i : Fin n) : some i ∈ edges n := by simp [edges]
theorem header (n : Nat) : none ∉ edges n := by simp [edges]

theorem missing (ok : Certificate x qs) (no : ¬(none ∈ qs ∧ x none = false)) : All qs := by
  intro i
  apply Classical.byContradiction
  intro absent
  let y : Input n := fun j =>
    if j = none then true else if j = some i then !(output x i) else x j
  have same : Agrees qs x y := by
    intro j seen
    by_cases head : j = none
    · subst j
      have yes : x none = true := by
        cases h : x none
        · exact (no ⟨seen,h⟩).elim
        · rfl
      simpa [y] using yes
    · have other : j ≠ some i := by rintro rfl;contradiction
      simp [y,head,other]
  have eq := congrFun (ok y same) i
  have ne : output y i = !(output x i) := by simp [output,y]
  rw [ne] at eq
  cases h : output x i <;> simp [h] at eq

theorem unpaid (ok : Certificate x qs) (no : none ∉ qs) : Quiet x := by
  intro i
  let y : Input n := fun j => if j = none then !x none else x j
  have same : Agrees qs x y := by
    intro j seen
    have other : j ≠ none := by rintro rfl;contradiction
    simp [y,other]
  have eq := congrFun (ok y same) i
  cases a : x none <;> cases b : x (some i) <;> simp [a,b,output,y] at *

theorem check :
    Certificate x qs ↔ (none ∈ qs ∧ x none = false) ∨ (All qs ∧ (none ∈ qs ∨ Quiet x)) := by
  constructor
  · intro ok
    by_cases zero : none ∈ qs ∧ x none = false
    · exact .inl zero
    · exact .inr ⟨missing ok zero,if yes : none ∈ qs then .inl yes else .inr (unpaid ok yes)⟩
  · intro valid y same
    funext i
    rcases valid with ⟨seen,off⟩|⟨all,seen|quiet⟩
    · simp [output,← same none seen,off]
    · rw [output,output,same _ seen,same _ (all i)]
    · simp [output,← same _ (all i),quiet i]

def bits (n code : Nat) : Input n
  | none => code.testBit n
  | some i => code.testBit i.val

def visible (n code : Nat) := (none :: edges n).filter (bits n code)

def quiet (x : Input n) := (List.finRange n).all (fun i => !(x (some i)))

theorem quiet_iff : quiet x ↔ Quiet x := by simp [quiet,Quiet]

def valid (x : Input n) (qs : List (Key n)) :=
  (qs.contains none && !(x none)) ||
    ((List.finRange n).all (fun i => qs.contains (some i)) && (qs.contains none || quiet x))

theorem valid_iff : valid x qs ↔ Certificate x qs := by
  simp [check,valid,All,quiet_iff]

end RCompress.LZ.Wave.Joint.Probe
