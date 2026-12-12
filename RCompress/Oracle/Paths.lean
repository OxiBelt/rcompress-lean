import RCompress.Reference.Scalar

/-!
Exact finite parsing. A selector proposes a literal or any legal copy at
a position. Each path consumes the indicated prefix and advances history.
Only the full selector has an unconditional completeness theorem.
-/
namespace RCompress.LZ

variable {p : Limits} {h s : Bytes} {t : Token} {ts : List Token} {d n : Nat}

theorem expands_split :
    Expands p h (t :: ts) s ↔
    Step p h t (s.take t.size) ∧
      Expands p (h ++ s.take t.size) ts (s.drop t.size) := by
  constructor
  · intro e
    obtain ⟨a, b, ha, hb, rfl⟩ := expands_cons.mp e
    rwa [← ha.size, List.take_left, List.drop_left, and_iff_right ha]
  · rintro ⟨ha, hb⟩
    exact expands_cons.mpr ⟨_, _, ha, hb, (List.take_append_drop _ _).symm⟩

/-- All positive integers through a bound. -/
def through (n : Nat) : List Nat := List.range' 1 n

@[simp] theorem mem_through : d ∈ through n ↔ 0 < d ∧ d ≤ n := by
  simp only [through, List.mem_range', Nat.one_mul]
  constructor
  · rintro ⟨i, _, rfl⟩
    omega
  · rintro ⟨_, _⟩
    exact ⟨d-1, by omega, by omega⟩

def distances (p : Limits) (h s : Bytes) (n : Nat) : List Nat :=
  (through (min p.window h.length)).filter fun d =>
    decide (step? p h (.copy d n) = some (s.take n))

theorem mem_distances :
    d ∈ distances p h s n ↔ Step p h (.copy d n) (s.take n) := by
  simp only [distances, List.mem_filter, mem_through, decide_eq_true_eq, step_iff]
  constructor
  · exact fun e => e.2
  · intro e
    exact ⟨⟨e.2.2.1, Nat.le_min.mpr ⟨e.1.1, e.2.2.2.1⟩⟩, e⟩

theorem distance_order (p : Limits) (h s : Bytes) (n : Nat) :
    (distances p h s n).Pairwise (· < ·) :=
  (List.pairwise_lt_range' ..).filter _

abbrev Selector := Bytes → Bytes → List Token
abbrev SelectDistances := Bytes → Bytes → Nat → List Nat

def edges (p : Limits) (ds : SelectDistances) (h s : Bytes) : List Token :=
  (s.take 1).map Token.lit ++
    (through (min p.maxLength s.length)).flatMap fun n =>
      (ds h s n).map (fun d => Token.copy d n)

def full (p : Limits) : Selector := edges p (distances p)

theorem copy_edge {ds : SelectDistances} :
    Token.copy d n ∈ edges p ds h s ↔
      (0 < n ∧ n ≤ min p.maxLength s.length) ∧ d ∈ ds h s n := by
  simp only [edges, List.mem_append, List.mem_map, List.mem_flatMap, mem_through]
  constructor
  · rintro (⟨_, _, eq⟩ | ⟨_, hn, _, hd, eq⟩)
    · contradiction
    · cases eq
      exact ⟨hn, hd⟩
  · rintro ⟨hn, hd⟩
    exact .inr ⟨_, hn, _, hd, rfl⟩

theorem lit_edge {ds : SelectDistances} {x : UInt8} :
    Token.lit x ∈ edges p ds h s ↔ s.take 1 = [x] := by
  cases s <;> simp [edges, List.mem_flatMap, eq_comm]

theorem mem_full : t ∈ full p h s ↔ Step p h t (s.take t.size) := by
  cases t with
  | lit _ => exact lit_edge
  | copy d n =>
    rw [full, copy_edge, mem_distances]
    constructor
    · exact fun e => e.2
    · intro e
      have len : min n s.length = n := by
        simpa only [Token.size, List.length_take] using e.size
      have r : Range p d n := e.1
      exact ⟨⟨r.2.1, Nat.le_min.mpr ⟨r.2.2.2, by omega⟩⟩, e⟩

def Path (g : Selector) (h s : Bytes) : List Token → Prop
  | [] => s = []
  | t :: ts => t ∈ g h s ∧ Path g (h ++ s.take t.size) (s.drop t.size) ts

theorem path_full : Path (full p) h s ts ↔ Expands p h ts s := by
  induction ts generalizing h s with
  | nil => exact expands_nil.symm
  | cons _ _ ih => rw [Path, mem_full, expands_split, ih]

theorem Path.mono {g f : Selector} (sub : ∀ h s t, t ∈ g h s → t ∈ f h s)
    (path : Path g h s ts) : Path f h s ts := by
  induction ts generalizing h s with
  | nil => exact path
  | cons _ _ ih => exact ⟨sub _ _ _ path.1, ih path.2⟩

/-- Include the empty path exactly when the remaining data are empty. -/
def stop (s : Bytes) : List (List Token) := if s = [] then [[]] else []

def paths (g : Selector) (h s : Bytes) : Nat → List (List Token)
  | 0 => stop s
  | fuel + 1 =>
    stop s ++ (g h s).flatMap fun t =>
      (paths g (h ++ s.take t.size) (s.drop t.size) fuel).map (t :: ·)

@[simp] theorem mem_stop : ts ∈ stop s ↔ ts = [] ∧ s = [] := by
  by_cases e : s = [] <;> simp [stop, e]

theorem mem_paths {g : Selector} {fuel : Nat} :
    ts ∈ paths g h s fuel ↔ Path g h s ts ∧ ts.length ≤ fuel := by
  induction fuel generalizing h s ts with
  | zero => cases ts <;> simp [paths, Path]
  | succ fuel ih =>
    cases ts with
    | nil => simp [paths, List.mem_flatMap, Path]
    | cons t ts =>
      simp [paths, List.mem_flatMap, ih, Path, and_assoc]
      constructor
      · rintro ⟨_, ht, _, hp, hl, rfl, rfl⟩
        exact ⟨ht, hp, hl⟩
      · rintro ⟨ht, hp, hl⟩
        exact ⟨_, ht, _, hp, hl, rfl, rfl⟩

def enumerate (p : Limits) (h s : Bytes) : List (List Token) :=
  paths (full p) h s s.length

theorem mem_enumerate : ts ∈ enumerate p h s ↔ Expands p h ts s := by
  rw [enumerate, mem_paths, path_full]
  exact ⟨And.left, fun r => ⟨r, r.progress⟩⟩

theorem enumerate_nonempty (p : Limits) (h s : Bytes) : enumerate p h s ≠ [] :=
  List.ne_nil_of_mem (mem_enumerate.mpr (literals p h s))

end RCompress.LZ
