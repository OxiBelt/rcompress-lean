import RCompress.Formats.Zstd.Reverse.BoundaryPacking

namespace RCompress.Zstd.Backward

def normalize (q : Cube) (k : Link) :=
  if derive q k = some q then Link.same else k

theorem sound (q : Cube) (k : Link) : derive q (normalize q k) = derive q k := by
  rw [normalize]
  split
  next eq => exact eq.symm
  · rfl

theorem separate (q : Cube) (k j : Link) (eq : derive q k = derive q j) :
    normalize q k = normalize q j := by
  cases q with
  | mk a b c =>
    cases k <;> cases j <;> try rfl
    all_goals cases c <;> simp [normalize,derive] at * <;> grind

def pack : Packed → Packed
  | none => none
  | some (q,k) => some (q,normalize q k)

theorem recover (q : Packed) : expand (pack q) = expand q := by
  cases q with
  | none => rfl
  | some prod => simp [pack,expand,sound]

theorem unique {p q : Packed} : pack p = pack q ↔ expand p = expand q := by
  constructor
  · intro same
    rw [← recover p,← recover q,same]
  · intro eq
    cases p with
    | none => cases q <;> simp [expand,Boundary.closed] at eq ⊢
    | some u =>
      cases q with
      | none => simp [expand,Boundary.closed] at eq
      | some v =>
        rcases u with ⟨u,k⟩
        rcases v with ⟨v,j⟩
        simp only [expand,Boundary.mk.injEq,Option.some.injEq] at eq
        obtain ⟨same,rfl⟩ := eq
        simp [pack,separate u k j same]

theorem cell_same {a b : Option Nat} (ab : ∀ v, fits b v → fits a v)
    (ba : ∀ v, fits a v → fits b v) : a = b := by
  have a1 := ab _ (inserted b 1)
  have a2 := ab _ (inserted b 2)
  have b1 := ba _ (inserted a 1)
  have b2 := ba _ (inserted a 2)
  cases a <;> cases b <;> simp [fits] at * <;> grind

theorem precision {x y : Need} (eq : ∀ r, accepts x r ↔ accepts y r) : x = y := by
  have same : x.isSome = y.isSome := by
    apply Bool.eq_iff_iff.mpr
    simp only [← live,eq]
  cases x <;> cases y <;> try contradiction
  · rfl
  case some.some a b =>
    have left : ∀ d, a.Holds (b.fill d) := fun d => (eq _).mpr (b.model d)
    have right : ∀ d, b.Holds (a.fill d) := fun d => (eq _).mp (a.model d)
    have first := cell_same (a := a.first) (b := b.first)
      (fun _ => field (left 1).1 (left 2).1) (fun _ => field (right 1).1 (right 2).1)
    have second := cell_same (a := a.second) (b := b.second)
      (fun _ => field (left 1).2.1 (left 2).2.1) (fun _ => field (right 1).2.1 (right 2).2.1)
    have third := cell_same (a := a.third) (b := b.third)
      (fun _ => field (left 1).2.2 (left 2).2.2) (fun _ => field (right 1).2.2 (right 2).2.2)
    cases a;cases b
    simp at *
    exact ⟨first,second,third⟩

theorem canonical {p q : Packed} :
    pack p = pack q ↔ ∀ n r, (expand p).Holds n r ↔ (expand q).Holds n r := by
  rw [unique]
  refine ⟨fun same _ _ => by rw [same],?_⟩
  intro h
  have a : (expand p).fresh = (expand q).fresh := precision (h 0)
  have b : (expand p).afterLiteral = (expand q).afterLiteral := precision (h 1)
  generalize expand p = x at *
  generalize expand q = y at *
  cases x;cases y
  rw [Boundary.mk.injEq]
  exact ⟨a,b⟩

def distinguish : Cube := ⟨some 4,some 7,some 3⟩

theorem all_four {k j : Link} :
    normalize distinguish k = normalize distinguish j ↔ k = j := by
  cases k <;> cases j <;> decide +kernel

end RCompress.Zstd.Backward
