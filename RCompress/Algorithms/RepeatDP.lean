import RCompress.Algorithms.RepeatSpace

/-!
Five-slot Viterbi recurrence for a fixed sequence of distance requests.
The price is additive per offset value. Charge traceback storage separately
from the constant-size live frontier.
-/
namespace RCompress.Zstd.DP

structure Label where
  state : Repeats
  cost : Nat
  rev : List Nat
  deriving Repr

structure Row where
  base : Repeats
  labels : List Label
  deriving Repr

def start (r : Repeats) : Row := ⟨r,[⟨r,0,[]⟩]⟩

def extend (price : Nat → Nat) (x : Label) (v : Nat) (s : Repeats) : Label :=
  ⟨s, x.cost + price v, v :: x.rev⟩

def expand (price : Nat → Nat) (row : Row) (q : Request) :=
  row.labels.flatMap fun x =>
    (aliases x.state q.literals q.distance).map fun (v,s) => extend price x v s

def select (xs : List Label) (r : Repeats) :=
  (xs.filter (fun x => x.state == r)).minOn? Label.cost

def advance (price : Nat → Nat) (row : Row) (q : Request) : Row :=
  let base := move row.base q.distance
  let xs := expand price row q
  ⟨base, (envelope base).filterMap (select xs)⟩

def run (price : Nat → Nat) (r : Repeats) (qs : List Request) :=
  qs.foldl (advance price) (start r)

def Valid (price : Nat → Nat) (r : Repeats) (qs : List Request) (x : Label) :=
  Realizes r qs x.rev.reverse x.state ∧ x.cost = (x.rev.reverse.map price).sum

def Coherent (row : Row) :=
  row.labels.length ≤ 5 ∧ ∀ x ∈ row.labels, x.state ∈ envelope row.base

variable {price : Nat → Nat} {r s t : Repeats} {xs : List Label} {x y : Label}
  {row : Row} {q : Request} {qs : List Request} {vs : List Nat}

theorem select_mem (got : select xs r = some x) : x ∈ xs ∧ x.state = r := by
  obtain ⟨mem, eq⟩ := List.mem_filter.mp (List.minOn?_mem got)
  exact ⟨mem, beq_iff_eq.mp eq⟩

theorem select_cover (mem : x ∈ xs) :
    ∃ y, select xs x.state = some y ∧ y.cost ≤ x.cost := by
  have m : x ∈ xs.filter (fun z => z.state == x.state) := List.mem_filter.mpr ⟨mem, by simp⟩
  exact ⟨_, List.minOn?_eq_some_minOn (List.ne_nil_of_mem m), List.apply_minOn_le_of_mem m⟩

theorem advance_sub (mem : y ∈ (advance price row q).labels) :
    y ∈ expand price row q ∧ y.state ∈ envelope (move row.base q.distance) := by
  obtain ⟨r, hr, got⟩ := List.mem_filterMap.mp mem
  obtain ⟨member, rfl⟩ := select_mem got
  exact ⟨member, hr⟩

theorem advance_coherent (price : Nat → Nat) (row : Row) (q : Request) :
    Coherent (advance price row q) :=
  ⟨List.length_filterMap_le .., fun _ mem => (advance_sub mem).2⟩

theorem start_coherent (r : Repeats) : Coherent (start r) := by
  refine ⟨by simp [start], ?_⟩
  intro x mem
  simp [start] at mem
  subst x
  exact envelope_self _

theorem fold_coherent (ok : Coherent row) (qs : List Request) :
    Coherent (qs.foldl (advance price) row) := by
  induction qs generalizing row with
  | nil => exact ok
  | cons q qs ih => exact ih (advance_coherent ..)

theorem run_bound (price : Nat → Nat) (r : Repeats) (qs : List Request) :
    (run price r qs).labels.length ≤ 5 :=
  (fold_coherent (price := price) (start_coherent r) qs).1

theorem expand_bound (ok : Coherent row) (q : Request) (price : Nat → Nat) :
    (expand price row q).length ≤ 20 := by
  apply Nat.le_trans (LZ.flatMap_bound _ _ 4 ?_) (Nat.mul_le_mul_right _ ok.1)
  intro x _
  rw [List.length_map]
  exact alias_bound ..

theorem advance_valid (valid : ∀ x ∈ row.labels, Valid price r qs x)
    (mem : y ∈ (advance price row q).labels) : Valid price r (qs ++ [q]) y := by
  obtain ⟨x, hx, edge⟩ := List.mem_flatMap.mp (advance_sub mem).1
  obtain ⟨⟨v,s⟩, alias, rfl⟩ := List.mem_map.mp edge
  obtain ⟨tr, hit⟩ := alias_iff.mp alias
  obtain ⟨run, cost⟩ := valid x hx
  unfold Valid
  simp only [extend, List.reverse_cons, List.map_append, List.sum_append, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil, Nat.add_zero, cost, and_true]
  exact run.append (.cons tr hit (.nil _))

theorem fold_valid (valid : ∀ x ∈ row.labels, Valid price r qs x) (post : List Request) :
    ∀ y ∈ (post.foldl (advance price) row).labels, Valid price r (qs ++ post) y := by
  induction post generalizing row qs with
  | nil => simpa using valid
  | cons q post ih =>
    intro y mem
    have step := ih (row := advance price row q) (qs := qs ++ [q])
      (fun _ mx => advance_valid valid mx) _ mem
    simpa using step

theorem run_valid (mem : x ∈ (run price r qs).labels) : Valid price r qs x := by
  have init : ∀ y ∈ (start r).labels, Valid price r [] y := by
    intro y hy
    simp [start] at hy
    subst y
    exact ⟨.nil _, rfl⟩
  exact fold_valid init qs _ mem

theorem advance_cover (ok : Coherent row) (mem : x ∈ row.labels)
    {v : Nat} (step : Transition x.state q.literals v s) (dist : s.first = q.distance) :
    ∃ y ∈ (advance price row q).labels, y.state = s ∧ y.cost ≤ x.cost + price v := by
  have ex : extend price x v s ∈ expand price row q :=
    List.mem_flatMap.mpr ⟨x, mem, List.mem_map.mpr ⟨(v,s), alias_iff.mpr ⟨step,dist⟩, rfl⟩⟩
  obtain ⟨y, hy, le⟩ := select_cover ex
  have member : s ∈ envelope (move row.base q.distance) := by
    rw [← dist]
    exact envelope_step (ok.2 x mem) step
  exact ⟨y, List.mem_filterMap.mpr ⟨s, member, hy⟩, (select_mem hy).2, le⟩

theorem fold_cover (path : Realizes r qs vs t) (ok : Coherent row) (mem : x ∈ row.labels)
    (eq : x.state = r) (price : Nat → Nat) :
    ∃ y ∈ (qs.foldl (advance price) row).labels, y.state = t ∧
      y.cost ≤ x.cost + (vs.map price).sum := by
  induction path generalizing row x with
  | nil => exact ⟨x, mem, eq, Nat.le_refl _⟩
  | cons step val _ ih =>
    rw [← eq] at step
    obtain ⟨y, hy, e, le⟩ := advance_cover (price := price) ok mem step val
    obtain ⟨z, hz, last, cost⟩ := ih (advance_coherent ..) hy e
    exact ⟨z, hz, last, by simp only [List.map_cons, List.sum_cons]; omega⟩

theorem run_cover (path : Realizes r qs vs t) (price : Nat → Nat) :
    ∃ y ∈ (run price r qs).labels, y.state = t ∧ y.cost ≤ (vs.map price).sum := by
  have init : (⟨r,0,[]⟩ : Label) ∈ (start r).labels := List.mem_cons_self ..
  simpa only [Nat.zero_add, run] using fold_cover path (start_coherent r) init rfl price

def best? (price : Nat → Nat) (r : Repeats) (qs : List Request) :=
  (run price r qs).labels.minOn? Label.cost

theorem best_optimal (ok : possible qs) (price : Nat → Nat) (r : Repeats) :
    ∃ x, best? price r qs = some x ∧ Valid price r qs x ∧
      ∀ vs s, Realizes r qs vs s → x.cost ≤ (vs.map price).sum := by
  obtain ⟨⟨vs, s⟩, mem⟩ := List.exists_mem_of_ne_nil _ (assignments_ne r ok)
  obtain ⟨candidate, hc, _⟩ := run_cover (assignments_iff.mp mem) price
  have ne := List.ne_nil_of_mem hc
  refine ⟨_, List.minOn?_eq_some_minOn ne, run_valid List.minOn_mem, ?_⟩
  intro vals state path
  obtain ⟨y, hy, _, le⟩ := run_cover path price
  exact Nat.le_trans (List.apply_minOn_le_of_mem hy) le

end RCompress.Zstd.DP
