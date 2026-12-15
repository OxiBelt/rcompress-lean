import RCompress.Formats.Container.PlacementVector

namespace RCompress.Container.Placement.Trade

def Beats (x y : Cost) :=
  x.bytes ≤ y.bytes ∧ x.queue ≤ y.queue ∧ x.available ≤ y.available ∧
    (x.bytes < y.bytes ∨ x.queue < y.queue ∨ x.available < y.available)

def Less (x y : Cost) :=
  x.bytes < y.bytes ∨ (x.bytes = y.bytes ∧
    (x.queue < y.queue ∨ (x.queue = y.queue ∧ x.available < y.available)))

instance (x y : Cost) : Decidable (Beats x y) := by unfold Beats;infer_instance
instance (x y : Cost) : Decidable (Less x y) := by unfold Less;infer_instance

def flip (x : Cost) : Cost := ⟨x.available,x.queue,x.bytes⟩
def later (x : Cost) : Cost := ⟨x.queue,x.available,x.bytes⟩

variable {a b c : Cost}

theorem earlier_test (order : Before a b) :
    Beats a b ↔ a.queue ≤ b.queue ∧ Less a b := by
  unfold Before at order
  unfold Beats Less
  omega

/-- When the queue can only increase, a later point can dominate
    only at equal queue cost. Comparing the queue first enforces
    exactly that restriction without a separate group pass. -/
theorem later_test (order : Before a b) (up : a.queue ≤ b.queue) :
    Beats b a ↔ Less (later b) (later a) := by
  unfold Before at order
  simp only [Beats,Less,later]
  omega

theorem flip_beats (x y : Cost) : Beats (flip x) (flip y) ↔ Beats x y := by
  simp only [Beats,flip];omega

theorem flip_order (x y : Cost) : Before (flip x) (flip y) ↔ Before y x := by
  simp only [Before,flip];omega

theorem irreflexive (a : Cost) : ¬ Beats a a := by simp [Beats]

theorem distinct (h : Beats a b) : a ≠ b := by
  rintro rfl;exact irreflexive _ h

theorem smaller (xy : Less a b) (yz : Less b c) : Less a c := by
  unfold Less at *;omega

theorem fork (xy : Less a b) (z : Cost) : Less a z ∨ Less z b := by
  unfold Less at *;omega

end RCompress.Container.Placement.Trade

namespace RCompress.Container.Placement.Trade

abbrev Best := Option Cost

def pick (q : Best) (x : Cost) : Best :=
  match q with
  | none => some x
  | some a => if Less x a then some x else some a

def cheaper (q : Best) (y : Cost) := q.any fun x => decide (Less x y)

theorem cheaper_add (q : Best) (x y : Cost) :
    cheaper (pick q x) y ↔ cheaper q y ∨ Less x y := by
  cases q with
  | none => simp [pick,cheaper]
  | some a =>
    by_cases h : Less x a
    · simp only [pick,cheaper,h,↓reduceIte,Option.any_some,decide_eq_true_eq]
      exact ⟨Or.inr,fun z => z.elim (smaller h) id⟩
    · simp only [pick,cheaper,h,↓reduceIte,Option.any_some,decide_eq_true_eq]
      exact ⟨Or.inl,fun z => z.elim id (fun hxy => (fork hxy a).resolve_left h)⟩

def minimum (xs : List Cost) := xs.foldl pick none

theorem fold (xs : List Cost) (q : Best) (y : Cost) :
    cheaper (xs.foldl pick q) y ↔ cheaper q y ∨ ∃ x ∈ xs, Less x y := by
  induction xs generalizing q with
  | nil => simp
  | cons a as ih =>
    rw [List.foldl_cons,ih,cheaper_add]
    simp [or_assoc]

theorem minimum_iff (xs : List Cost) (y : Cost) :
    cheaper (minimum xs) y ↔ ∃ x ∈ xs, Less x y := by
  rw [minimum,fold]
  simp [cheaper]

/-- Equal measurements do not dominate each other, even if
    they originated in distinct positions. -/
theorem equal_kept (x y : Cost) (h : x = y) : ¬ Beats x y := h ▸ irreflexive _

theorem unchecked_queue :
    let a : Cost := ⟨1,4,1⟩
    let b : Cost := ⟨2,3,2⟩
    Before a b ∧ Less a b ∧ ¬Beats a b := by
  unfold Before;decide

end RCompress.Container.Placement.Trade
