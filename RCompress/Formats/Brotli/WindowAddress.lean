import Init

/-!
Fix a resolved Brotli command trace. A site consists of the number
of already emitted bytes *after* literal insertion and the distance
obtained after any recent-offset substitution.
-/
namespace RCompress.Brotli.Resize

structure Site where
  position : Nat
  distance : Nat
  deriving Repr, DecidableEq, Inhabited

inductive Address where
  | history (back : Nat)
  | shared (fromEnd : Nat)
  | word (index : Nat)
  deriving Repr, DecidableEq

def address (lz window : Nat) (s : Site) :=
  let m := min window s.position
  if s.distance ≤ m then Address.history s.distance
  else if s.distance ≤ m+lz then .shared (s.distance-m)
  else .word (s.distance-m-lz-1)

def need (s : Site) := min s.position s.distance

variable {a b k : Nat} {s : Site}

theorem same {lz : Nat} :
    address lz a s = address lz b s ↔ min a (need s) = min b (need s) := by
  unfold address need
  dsimp only
  grind

def Stable (lz a b : Nat) (sites : List Site) :=
  ∀ s ∈ sites, address lz a s = address lz b s

def bound : List Site → Nat
  | [] => 0
  | s::ss => max (need s) (bound ss)

/-- Tail accumulation needs a single maximum. -/
def measure (acc : Nat) : List Site → Nat
  | [] => acc
  | s::ss => measure (max acc (need s)) ss

theorem measure_eq (acc : Nat) (ss : List Site) : measure acc ss = max acc (bound ss) := by
  induction ss generalizing acc with
  | nil => simp [measure,bound]
  | cons s ss ih => rw [measure,ih,bound,Nat.max_assoc]

theorem append (xs ys : List Site) : bound (xs ++ ys) = max (bound xs) (bound ys) := by
  induction xs with
  | nil => simp [bound]
  | cons x xs ih => rw [List.cons_append,bound,ih,bound,Nat.max_assoc]

variable {xs : List Site}

theorem characterize :
    Stable k a b xs ↔ min a (bound xs) = min b (bound xs) := by
  induction xs with
  | nil => simp [Stable,bound]
  | cons s xs ih =>
    rw [Stable,List.forall_mem_cons,same,← Stable,ih,bound]
    omega

theorem alternatives :
    Stable k a b xs ↔ a = b ∨ (bound xs ≤ a ∧ bound xs ≤ b) := by
  rw [characterize]
  omega

theorem pinned (hit : ∃ s ∈ xs, a < s.position ∧ a < s.distance) :
    Stable k a b xs ↔ a = b := by
  obtain ⟨x,mem,p,d⟩ := hit
  constructor
  · intro ok
    have eq := same.mp (ok x mem)
    unfold need at eq
    omega
  · intro eq; exact alternatives.mpr (.inl eq)

theorem shrink (le : b ≤ a) :
    Stable k a b xs ↔ min a (bound xs) ≤ b := by
  rw [alternatives]; omega

theorem floor (k a : Nat) (xs : List Site) :
    Stable k a (min a (bound xs)) xs ∧
      ∀ b, Stable k a b xs → min a (bound xs) ≤ b := by
  exact ⟨(shrink (Nat.min_le_left ..)).mpr (Nat.le_refl _),fun b h => by
    rw [alternatives] at h; omega⟩

end RCompress.Brotli.Resize
