import Init

/-!
Plan independent selections whose encoded sizes add and whose
declared windows combine by maximum. The window objective here
is for serial processing. Parallel residency is a different model.
-/
namespace RCompress.SeriesCost

structure Bill where
  bytes : Nat
  peak : Nat
  deriving DecidableEq, Repr, Inhabited

def zero : Bill := ⟨0,0⟩

def plus (a b : Bill) := Bill.mk (a.bytes+b.bytes) (max a.peak b.peak)

def Better (a b : Bill) :=
  a.bytes ≤ b.bytes ∧ (a.bytes = b.bytes → a.peak ≤ b.peak)

instance (a b : Bill) : Decidable (Better a b) := by unfold Better; infer_instance

def Covers (a b : Bill) := a.bytes ≤ b.bytes ∧ a.peak ≤ b.peak

variable {a b c d : Bill}

theorem Better.total (a b : Bill) : Better a b ∨ Better b a := by
  unfold Better; omega

theorem Better.refl (a : Bill) : Better a a := by simp [Better]

theorem Better.trans (x : Better a b) (y : Better b c) : Better a c := by
  unfold Better at *; omega

theorem Better.antisymm (x : Better a b) (y : Better b a) : a = b := by
  cases a; cases b
  simp only [Better] at *
  congr <;> omega

theorem Better.join (x : Better a b) (y : Better c d) : Better (plus a c) (plus b d) := by
  unfold Better at *
  simp only [plus]
  omega

theorem Covers.better (x : Covers a b) : Better a b := ⟨x.1,fun _ => x.2⟩

variable {α : Type} {price : α → Bill} {w : Nat} {xs : List α} {x : α}

def Eligible (price : α → Bill) (w : Nat) (xs : List α) (x : α) :=
  x ∈ xs ∧ (price x).peak ≤ w

def Best (price : α → Bill) (w : Nat) (xs : List α) (x : α) :=
  Eligible price w xs x ∧ ∀ y, Eligible price w xs y → Better (price x) (price y)

/-- Prefer the leftmost entry on an exact tie. -/
def pick (price : α → Bill) (w : Nat) : List α → Option α
  | [] => none
  | y :: ys =>
    let rest := pick price w ys
    if (price y).peak ≤ w then
      match rest with
      | none => some y
      | some z => if Better (price y) (price z) then some y else some z
    else rest

theorem pick_spec (price : α → Bill) (w : Nat) (xs : List α) :
    match pick price w xs with
    | none => ∀ y, ¬Eligible price w xs y
    | some x => Best price w xs x := by
  induction xs with
  | nil => simp [pick,Eligible]
  | cons y ys ih =>
    rw [pick]
    cases e : pick price w ys with
    | none =>
      rw [e] at ih
      simp only [Best,Eligible,List.mem_cons] at ih ⊢
      by_cases yes : (price y).peak ≤ w
      · rw [ite_eq_left yes]
        refine ⟨⟨.inl rfl,yes⟩,?_⟩
        rintro z ⟨rfl|later,ok⟩
        · exact Better.refl _
        · exact False.elim (ih z ⟨later,ok⟩)
      · rw [ite_eq_right yes]
        grind
    | some z =>
      rw [e] at ih
      simp only [Best,Eligible,List.mem_cons] at ih ⊢
      obtain ⟨⟨inside,le⟩,best⟩ := ih
      have zWins (won : (price y).peak ≤ w → Better (price z) (price y)) :
          Best price w (y::ys) z := by
        refine ⟨⟨List.mem_cons_of_mem _ inside,le⟩,?_⟩
        intro v h
        rcases List.mem_cons.mp h.1 with rfl|later
        · exact won h.2
        · exact best v ⟨later,h.2⟩
      by_cases yes : (price y).peak ≤ w
      · rw [ite_eq_left yes]
        by_cases won : Better (price y) (price z)
        · rw [ite_eq_left won]
          refine ⟨⟨.inl rfl,yes⟩,?_⟩
          rintro v ⟨rfl|later,ok⟩
          · exact Better.refl _
          · exact won.trans (best v ⟨later,ok⟩)
        · rw [ite_eq_right won]
          simpa only [Best,Eligible,List.mem_cons] using
            zWins (fun _ => (Better.total ..).resolve_left won)
      · rw [ite_eq_right yes]
        simpa only [Best,Eligible,List.mem_cons] using zWins (fun h => False.elim (yes h))

end RCompress.SeriesCost
