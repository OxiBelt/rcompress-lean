import Init

/-!
RFC 8878 §3.1.1.5. A transition returns the entire new history. Its
first entry is the distance used. Duplicates are significant.
-/
namespace RCompress.Zstd

structure Repeats where
  first : Nat
  second : Nat
  third : Nat
  deriving DecidableEq, BEq, ReflBEq, LawfulBEq, Repr, Inhabited

def initial : Repeats := ⟨1,4,8⟩

def Repeats.Positive (r : Repeats) := 0 < r.first ∧ 0 < r.second ∧ 0 < r.third

def Transition (r : Repeats) (literals value : Nat) (s : Repeats) : Prop :=
  (3 < value ∧ s = ⟨value-3, r.first, r.second⟩) ∨
  (0 < literals ∧ value = 1 ∧ s = r) ∨
  (((0 < literals ∧ value = 2) ∨ (literals = 0 ∧ value = 1)) ∧
    s = ⟨r.second, r.first, r.third⟩) ∨
  (((0 < literals ∧ value = 3) ∨ (literals = 0 ∧ value = 2)) ∧
    s = ⟨r.third, r.first, r.second⟩) ∨
  (literals = 0 ∧ value = 3 ∧ 1 < r.first ∧ s = ⟨r.first-1, r.first, r.second⟩)

def resolve (r : Repeats) (literals value : Nat) : Option Repeats :=
  if value = 0 then none
  else if 3 < value then some ⟨value-3, r.first, r.second⟩
  else
    let slot := if literals = 0 then value + 1 else value
    if slot = 1 then some r
    else if slot = 2 then some ⟨r.second, r.first, r.third⟩
    else if slot = 3 then some ⟨r.third, r.first, r.second⟩
    else if r.first > 1 then some ⟨r.first-1, r.first, r.second⟩
    else none

variable {r s : Repeats} {l v d : Nat}

theorem resolve_iff : resolve r l v = some s ↔ Transition r l v s := by
  unfold resolve Transition
  grind

theorem Transition.positive (pos : r.Positive) (t : Transition r l v s) : s.Positive := by
  unfold Repeats.Positive at *
  rcases t with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ <;>
    (try simp only) <;> omega

theorem Transition.values (t : Transition r l v s) : 0 < v ∧ (v ≤ 3 ∨ v = s.first + 3) := by
  rcases t with ⟨_, rfl⟩ | ⟨_, _, rfl⟩ | ⟨_, rfl⟩ | ⟨_, rfl⟩ | ⟨_, _, _, rfl⟩ <;>
    (try simp only) <;> omega

/-- Enumerate every encoding of a requested distance, including the
    explicit encoding even when a repeat value also exists. -/
def aliases (r : Repeats) (l d : Nat) : List (Nat × Repeats) :=
  [1,2,3,d+3].filterMap fun v => do
    let s ← resolve r l v
    if s.first = d then some (v,s) else none

theorem alias_iff : (v,s) ∈ aliases r l d ↔ Transition r l v s ∧ s.first = d := by
  unfold aliases
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨x, _, eq⟩
    obtain ⟨u, hu, eq⟩ := Option.bind_eq_some_iff.mp eq
    split at eq
    next hit => cases eq; exact ⟨resolve_iff.mp hu, hit⟩
    next => contradiction
  · rintro ⟨t, rfl⟩
    have := t.values
    refine ⟨v, by simp; omega, ?_⟩
    simp [resolve_iff.mpr t]

theorem raw_alias (r : Repeats) (l : Nat) (hd : 0 < d) :
    (d+3, ⟨d, r.first, r.second⟩) ∈ aliases r l d := by
  rw [alias_iff]
  exact ⟨Or.inl ⟨by omega, by simp⟩, rfl⟩

theorem alias_bound (r : Repeats) (l d : Nat) : (aliases r l d).length ≤ 4 :=
  List.length_filterMap_le ..

/-- Corrected offset value 3 in the penultimate row of RFC 8878 table 18.
    The next repeat swaps the first two positions and keeps the third. -/
theorem corrected_tail :
    resolve ⟨2222,1111,3333⟩ 0 3 = some ⟨2221,2222,1111⟩ ∧
    resolve ⟨2221,2222,1111⟩ 0 1 = some ⟨2222,2221,1111⟩ := by
  decide +kernel

end RCompress.Zstd
