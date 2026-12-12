import RCompress.Formats.Zstd.Repeat
import RCompress.Algorithms.Periodic

/-!
Sequence execution after entropy decoding, with a separate literal pool.
Keep the two readings of the window boundary explicit. Dictionary bytes
are a distinct prefix, never part of the caller's output budget.
-/
namespace RCompress.Zstd

inductive WindowRule where
  | rfc
  | inclusive
  deriving DecidableEq, Repr

structure Context where
  window : Nat
  dictionary : Bytes := []
  rule : WindowRule := .rfc
  deriving Repr

def Context.allowed (c : Context) (written d : Nat) : Prop :=
  match c.rule with
  | .rfc => if d ≤ written then d < c.window else written ≤ c.window
  | .inclusive => if d ≤ written then d ≤ c.window else written < c.window

instance (c : Context) (written d : Nat) : Decidable (c.allowed written d) := by
  unfold Context.allowed
  cases c.rule <;> simp only <;> infer_instance

structure Sequence where
  literals : Nat
  offset : Nat
  length : Nat
  deriving Repr, DecidableEq

def sized (q : Sequence) : Prop :=
  q.literals ≤ 131071 ∧ 3 ≤ q.length ∧ q.length ≤ 131074

instance (q : Sequence) : Decidable (sized q) := by unfold sized; infer_instance

/-- A literal pool suffix is copied verbatim after the final sequence. -/
inductive Executes (c : Context) :
    Repeats → Bytes → Bytes → List Sequence → Bytes → Repeats → Prop where
  | last (r h pool) : Executes c r h pool [] pool r
  | next {r : Repeats} {h lits pool : Bytes} {q : Sequence} {qs : List Sequence} {copy rest : Bytes} {s t : Repeats} :
    sized q → lits.length = q.literals →
    Transition r q.literals q.offset s →
    c.allowed (h.length + q.literals) s.first →
    copy.length = q.length → LZ.Copy (c.dictionary ++ h ++ lits) s.first copy →
    Executes c s (h ++ lits ++ copy) pool qs rest t →
    Executes c r h (lits ++ pool) (q :: qs) (lits ++ copy ++ rest) t

def execute (c : Context) (r : Repeats) (h pool : Bytes) (limit : Nat) :
    List Sequence → Option (Bytes × Repeats)
  | [] => if pool.length ≤ limit then some (pool, r) else none
  | q :: qs => do
    let s ← resolve r q.literals q.offset
    let front := pool.take q.literals
    let history := c.dictionary ++ h ++ front
    let used := q.literals + q.length
    if sized q ∧ front.length = q.literals ∧
        c.allowed (h.length + q.literals) s.first ∧
        0 < s.first ∧ s.first ≤ history.length ∧ used ≤ limit then
      let a := LZ.periodic history s.first q.length
      let (b,t) ← execute c s (h ++ front ++ a) (pool.drop q.literals) (limit-used) qs
      return (front ++ a ++ b,t)
    else none

variable {c : Context} {r t : Repeats} {h pool out : Bytes} {k : Nat} {qs : List Sequence}

theorem execution_sound (run : execute c r h pool k qs = some (out,t)) :
    Executes c r h pool qs out t ∧ out.length ≤ k := by
  induction qs generalizing r h pool out k with
  | nil =>
    rw [execute] at run
    split at run
    next enough => cases run; exact ⟨.last .., enough⟩
    next => contradiction
  | cons q qs ih =>
    rw [execute] at run
    obtain ⟨s, next, got⟩ := Option.bind_eq_some_iff.mp run
    dsimp only at got
    split at got
    next guard =>
      obtain ⟨size, len, range, pos, avail, cap⟩ := guard
      obtain ⟨⟨b,u⟩, recEq, eq⟩ := Option.bind_eq_some_iff.mp got
      cases eq
      obtain ⟨tail, bound⟩ := ih recEq
      have spec := Executes.next size len (resolve_iff.mp next) range LZ.periodic_length
        (LZ.periodic_spec pos avail) tail
      rw [List.take_append_drop] at spec
      exact ⟨spec, by simp only [List.length_append, LZ.periodic_length]; omega⟩
    next => contradiction

theorem Executes.complete (spec : Executes c r h pool qs out t) (limit : out.length ≤ k) :
    execute c r h pool k qs = some (out,t) := by
  induction spec generalizing k with
  | last => simp [execute, limit]
  | @next r h a pool q qs frag rest s t size len tr range n copy _ ih =>
    have eq : frag = LZ.periodic (c.dictionary ++ h ++ a) s.first q.length := by
      rw [LZ.periodic_eq_scalar copy.1 copy.2.1, ← n]
      exact copy.unique
    subst frag
    rw [List.length_append, List.length_append, LZ.periodic_length] at limit
    have cap : q.literals + q.length ≤ k := by omega
    have tail := ih (k := k - (q.literals+q.length)) (by omega)
    have take : (a ++ pool).take q.literals = a := by rw [← len, List.take_left]
    have drop : (a ++ pool).drop q.literals = pool := by rw [← len, List.drop_left]
    rw [execute]
    simp only [resolve_iff.mpr tr, Option.bind_eq_bind, Option.bind_some, take, drop]
    rw [ite_eq_left ⟨size,len,range,copy.1,copy.2.1,cap⟩]
    simp only [tail, Option.bind_some, Option.pure_def]

theorem execute_iff : execute c r h pool k qs = some (out,t) ↔
    Executes c r h pool qs out t ∧ out.length ≤ k :=
  ⟨execution_sound, fun ⟨e,b⟩ => e.complete b⟩

theorem Executes.account (spec : Executes c r h pool qs out t) :
    out.length = pool.length + (qs.map Sequence.length).sum := by
  induction spec with
  | last => simp
  | next _ _ _ _ n _ _ ih =>
    simp only [List.length_append, List.map_cons, List.sum_cons]
    omega

theorem Executes.offsets_positive (spec : Executes c r h pool qs out t) (ok : r.Positive) :
    t.Positive := by
  induction spec with
  | last => exact ok
  | next _ _ step _ _ _ _ ih => exact ih (step.positive ok)

end RCompress.Zstd
