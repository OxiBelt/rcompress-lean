import Init

/-! Forward optimization when every transition is monotone in the
    previous absolute cost. Stored-block alignment is the motivating
    application. No additivity or strict monotonicity is required. -/
namespace RCompress.Cut

structure Edge (α : Type) where
  src : Nat
  piece : α
  deriving BEq, Repr

structure Graph (α : Type) where
  incoming : Nat → List (Edge α)
  advance : α → Nat → Nat
  earlier : ∀ j e, e ∈ incoming (j+1) → e.src < j+1
  total : ∀ j, incoming (j+1) ≠ []
  mono : ∀ x a b, a ≤ b → advance x a ≤ advance x b

structure Label (α : Type) where
  cost : Nat := 0
  rev : List α := []
  deriving BEq, Repr, Inhabited

variable {α : Type}

def append (g : Graph α) (e : Edge α) (x : Label α) : Label α :=
  ⟨g.advance e.piece x.cost,e.piece::x.rev⟩

inductive Path (g : Graph α) : Nat → Label α → Prop where
  | origin : Path g 0 {}
  | edge {j e x} : e ∈ g.incoming (j+1) → Path g e.src x → Path g (j+1) (append g e x)

structure Best (g : Graph α) (j : Nat) (x : Label α) : Prop where
  path : Path g j x
  least : ∀ y, Path g j y → x.cost ≤ y.cost

variable {g : Graph α} {j : Nat} {x : Label α}

theorem origin_best (g : Graph α) : Best g 0 {} := by
  refine ⟨.origin,?_⟩
  intro y h;cases h;exact Nat.le_refl _

theorem Path.steps (p : Path g j x) : x.rev.length ≤ j := by
  induction p with
  | origin => exact Nat.le_refl _
  | edge mem _ ih =>
    have := g.earlier _ _ mem
    rw [append];simp only [List.length_cons];omega

def enumerate (g : Graph α) : Nat → Nat → List (Label α)
  | _,0 => [{}]
  | 0,_+1 => []
  | n+1,j+1 => (g.incoming (j+1)).flatMap fun e =>
    (enumerate g n e.src).map (append g e)

theorem enumerated {n : Nat} (enough : j ≤ n) : x ∈ enumerate g n j ↔ Path g j x := by
  induction n generalizing j x with
  | zero =>
    have : j = 0 := by omega
    subst j
    rw [enumerate,List.mem_singleton]
    exact ⟨fun h => h.symm ▸ Path.origin,fun p => by cases p;rfl⟩
  | succ n ih =>
    cases j with
    | zero =>
      rw [enumerate,List.mem_singleton]
      exact ⟨fun h => h.symm ▸ Path.origin,fun p => by cases p;rfl⟩
    | succ j =>
      rw [enumerate]
      constructor
      · intro mem
        obtain ⟨e,where_,rest⟩ := List.mem_flatMap.mp mem
        obtain ⟨y,got,rfl⟩ := List.mem_map.mp rest
        have := g.earlier j e where_
        exact .edge where_ ((ih (by omega)).mp got)
      · intro path
        cases path with
        | @edge j e y allowed prior =>
          have := g.earlier j e allowed
          exact List.mem_flatMap.mpr ⟨e,allowed,List.mem_map.mpr ⟨y,(ih (by omega)).mpr prior,rfl⟩⟩

end RCompress.Cut
