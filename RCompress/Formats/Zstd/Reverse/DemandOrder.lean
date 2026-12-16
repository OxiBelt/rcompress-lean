import RCompress.Formats.Zstd.Reverse.DemandStep

namespace RCompress.Zstd.Backward

def Covers (x y : Need) := ∀ r, accepts y r → accepts x r

theorem Covers.refl (x : Need) : Covers x x := fun _ h => h

theorem Covers.trans {a b c : Need} (x : Covers a b) (y : Covers b c) : Covers a c :=
  fun r h => x r (y r h)

def test (x : Need) : Need → Bool
  | none => true
  | some y => decide (accepts x (y.fill 1) ∧ accepts x (y.fill 2))

theorem field {f g : Option Nat} {a : Nat} (x : fits f (g.getD 1))
    (y : fits f (g.getD 2)) (v : fits g a) : fits f a := by
  cases g <;> simp [fits] at * <;> grind

theorem pair {x y : Cube} (one : x.Holds (y.fill 1)) (two : x.Holds (y.fill 2)) :
    ∀ r, y.Holds r → x.Holds r :=
  fun _ h => ⟨field one.1 two.1 h.1,field one.2.1 two.2.1 h.2.1,field one.2.2 two.2.2 h.2.2⟩

theorem exact {x y : Need} : test x y ↔ Covers x y := by
  cases y with
  | none => exact iff_of_true rfl (fun _ h => False.elim h)
  | some q =>
    rw [test,decide_eq_true_eq]
    refine ⟨?_,fun h => ⟨h _ (q.model 1),h _ (q.model 2)⟩⟩
    cases x with
    | none => exact fun h => False.elim h.1
    | some a => exact fun h => pair h.1 h.2

instance (x y : Need) : Decidable (Covers x y) := decidable_of_iff _ exact

theorem Covers.prepend {x y : Need} (le : Covers x y) (l d v : Nat) :
    Covers (pull l d v x) (pull l d v y) := by
  intro r accepted
  obtain ⟨s,a,b,h⟩ := iff_step.mp accepted
  exact iff_step.mpr ⟨s,a,b,le _ h⟩

theorem witness {x y : Need} (no : ¬ Covers x y) :
    ∃ r, accepts y r ∧ ¬ accepts x r := by
  cases y with
  | none => exact (no (fun _ h => False.elim h)).elim
  | some q =>
    by_cases yes : accepts x (q.fill 1)
    · exact ⟨_,q.model 2,fun h => no (exact.mp ((decide_eq_true_eq).mpr ⟨yes,h⟩))⟩
    · exact ⟨_,q.model 1,yes⟩

theorem one_insufficient (r : Repeats) :
    ∃ a, accepts a r ∧ ¬ Covers a (some any) := by
  let q : Cube := ⟨some r.first,none,none⟩
  refine ⟨some q,⟨.inr rfl,.inl rfl,.inl rfl⟩,?_⟩
  intro ok
  have h : q.Holds ⟨r.first+1,r.second,r.third⟩ := ok _ (any_ok _)
  have : r.first+1 = r.first := (Move.matchSlot ..).mp h.1
  omega

end RCompress.Zstd.Backward
