import RCompress.Algorithms.RepeatPair

/-!
A five-state envelope for all offset-value assignments of one fixed
sequence of actual distances. The anchor carries the move-to-front
history with duplicates suppressed. The real codec may keep duplicates.
-/
namespace RCompress.Zstd

def envelope (r : Repeats) : List Repeats :=
  let a := r.first
  let b := r.second
  [⟨a,a,a⟩, ⟨a,a,b⟩, ⟨a,b,a⟩, ⟨a,b,b⟩, r]

def move (r : Repeats) (d : Nat) : Repeats :=
  if d = r.first then r
  else if d = r.second then ⟨d,r.first,r.third⟩
  else ⟨d,r.first,r.second⟩

def anchor (r : Repeats) (qs : List Request) :=
  qs.foldl (fun base q => move base q.distance) r

variable {base r t : Repeats} {l v : Nat} {qs : List Request} {vs : List Nat}

theorem envelope_self (r : Repeats) : r ∈ envelope r := by simp [envelope]

theorem envelope_step (within : r ∈ envelope base) (step : Transition r l v t) :
    t ∈ envelope (move base t.first) := by
  simp only [envelope, List.mem_cons, List.not_mem_nil, or_false] at within ⊢
  unfold Transition at step
  unfold move
  cases base
  rcases within with rfl | rfl | rfl | rfl | rfl <;>
    rcases step with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ <;>
    grind

theorem Realizes.within (run : Realizes r qs vs t) (start : r ∈ envelope base) :
    t ∈ envelope (anchor base qs) := by
  induction run generalizing base with
  | nil => exact start
  | cons tr dist _ ih =>
    rw [anchor, List.foldl_cons, ← dist]
    exact ih (envelope_step start tr)

theorem assignment_states (mem : (vs,t) ∈ assignments r qs) :
    t ∈ envelope (anchor r qs) :=
  (assignments_iff.mp mem).within (envelope_self _)

theorem five_bound {states : List Repeats} (unique : states.Nodup)
    (reachable : ∀ s ∈ states, ∃ xs, Realizes r qs xs s) : states.length ≤ 5 := by
  apply unique.length_le_of_subset (l₂ := envelope (anchor r qs))
  intro s h
  obtain ⟨xs, run⟩ := reachable s h
  exact run.within (envelope_self r)

/-- Tightness, with one literal before each match. Enough history for
    the first match may come from a previous block. -/
def fiveWitness : List Request := [⟨1,4⟩, ⟨1,1⟩, ⟨1,1⟩, ⟨1,1⟩]

theorem five_tight :
    (envelope initial).Nodup ∧ (envelope initial).length = 5 ∧
    ∀ s ∈ envelope initial, s ∈ (assignments initial fiveWitness).map Prod.snd := by
  simp only [envelope, List.forall_mem_cons, List.not_mem_nil, false_implies, implies_true]
  decide +kernel

end RCompress.Zstd
