import RCompress.Spec.CycleForced

namespace RCompress.LZ.Rotate

/-- Original chronological addresses form the coordinate system.
    Replace [0, low) and [cursor, cursor + high) and rotate the
    oldest element to cursor. -/
structure Plan where
  cursor : Nat
  low : Nat
  high : Nat
  deriving BEq, DecidableEq, Repr, Inhabited

def layout (w d n c : Nat) : Plan :=
  ⟨c,min c (last w d n c),first w d n c-c⟩

def plan (w d n : Nat) := layout w d n (select w d n)

def Plan.Valid (p : Plan) (w : Nat) := p.cursor < w ∧ p.low ≤ p.cursor ∧ p.cursor+p.high ≤ w

def Plan.writes (p : Plan) := p.low + p.high

def Plan.active (p : Plan) (y : Nat) :=
  decide (y < p.low ∨ p.cursor ≤ y ∧ y < p.cursor+p.high)

variable {w d n c y : Nat}

theorem bounds (cur : c < w) (d n : Nat) :
    c ≤ first w d n c ∧ first w d n c ≤ w := by
  unfold first;split <;> first | omega | split <;> omega

theorem valid (cur : c < w) (d n : Nat) : (layout w d n c).Valid w := by
  have := bounds cur d n
  simp only [Plan.Valid,layout];omega

theorem amount (pos : 0 < d) (cur : c < w) (n : Nat) :
    (layout w d n c).writes = cost w d n c := by
  have := bounds cur d n
  rw [cost,formula pos cur,Plan.writes,layout];dsimp;omega

theorem exactMask (pos : 0 < d) (cur : c < w) (n : Nat) (room : y < w) :
    (layout w d n c).active y = false ↔ reuse w d n c y := by
  have := bounds cur d n
  rw [Plan.active,decide_eq_false_iff_not]
  simp only [layout]
  by_cases eq : c ≤ y
  · rw [before pos eq room];omega
  · rw [after pos cur (by omega)];omega

theorem masks (pos : 0 < d) (cur : c < w) (n : Nat) :
    (List.range w).countP (layout w d n c).active = cost w d n c := by
  have add (xs : List Nat) (room : ∀ y ∈ xs, y < w) :
      xs.countP (layout w d n c).active + xs.countP (reuse w d n c) = xs.length := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      obtain ⟨hit,left⟩ := List.forall_mem_cons.mp room
      have test := exactMask pos cur n hit
      have low := ih left
      rw [List.countP_cons,List.countP_cons,List.length_cons]
      cases h : (layout w d n c).active x <;> cases k : reuse w d n c x <;>
        simp [h,k] at test ⊢ <;> omega
  have eq := add (List.range w) (fun _ i => List.mem_range.mp i)
  rw [List.length_range] at eq
  unfold cost kept;omega

theorem optimal (room : 0 < w) (pos : 0 < d) (n : Nat) :
    let winner := plan w d n
    winner.Valid w ∧ Universal w d n winner.cursor winner.active ∧
      winner.writes = optimum w d n ∧
      ∀ c < w, ∀ test, Universal w d n c test → winner.writes ≤ (List.range w).countP test := by
  obtain ⟨inside,least⟩ := selected room pos n
  have eq := (amount pos inside n).trans least
  exact ⟨valid inside d n,(forced pos inside).mpr (fun _ small => (exactMask pos inside n small).mp),
    eq,fun _ cur _ all => Nat.le_trans (Nat.le_of_eq eq) (barrier pos cur all)⟩

end RCompress.LZ.Rotate
