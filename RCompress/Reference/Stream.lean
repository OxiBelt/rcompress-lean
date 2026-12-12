import RCompress.Reference.Scalar

/-!
Token-boundary streaming. The caller owns the returned chunk. Each advance
retains only a suffix and tests the output limit *before* materialization.
If both checks fail the resource limit takes precedence.
-/
namespace RCompress.LZ

def retain (w : Nat) (h : Bytes) : Bytes := h.drop (h.length - w)

@[simp] theorem retain_length (w : Nat) (h : Bytes) :
    (retain w h).length = min w h.length := by
  simp only [retain, List.length_drop]
  omega

theorem retain_append (w : Nat) (h a : Bytes) :
    retain w (retain w h ++ a) = retain w (h ++ a) := by
  unfold retain
  rw [← List.drop_append_of_le_length (Nat.sub_le h.length w), List.length_drop,
    List.drop_drop, List.length_append]
  congr 1
  omega

variable {p : Limits} {h a out : Bytes} {t : Token} {ts : List Token} {d w : Nat}

theorem copy_retain (hw : d ≤ w) : Copy (retain w h) d a ↔ Copy h d a := by
  unfold Copy
  rw [retain_length]
  by_cases hd : d ≤ h.length
  · have ok : d ≤ min w h.length := by omega
    have idx (i : Nat) : (retain w h ++ a)[min w h.length - d + i]? =
        (h ++ a)[h.length - d + i]? := by
      unfold retain
      rw [← List.drop_append_of_le_length (Nat.sub_le h.length w), List.getElem?_drop]
      congr 1
      omega
    simp only [idx, ok, hd]
  · have bad : ¬d ≤ min w h.length := by omega
    simp [bad, hd]

theorem step_retain : Step p (retain p.window h) t a ↔ Step p h t a := by
  cases t with
  | lit _ => rfl
  | copy d n =>
    simp only [Step]
    by_cases r : Range p d n
    · rw [copy_retain r.1]
    · simp [r]

structure State where
  history : Bytes
  left : Nat
  deriving DecidableEq, Repr, BEq

inductive Fault where
  | invalid
  | outputLimit
  deriving DecidableEq, Repr, BEq

def start (p : Limits) (h : Bytes) (limit : Nat) : State :=
  ⟨retain p.window h, limit⟩

def advance (p : Limits) (s : State) (t : Token) : Except Fault (Bytes × State) :=
  if t.size ≤ s.left then
    match step? p s.history t with
    | none => .error .invalid
    | some a => .ok (a, start p (s.history ++ a) (s.left - t.size))
  else .error .outputLimit

/-- Serial composition also preserves the first failure and the final state. -/
def chain (x : Except Fault (Bytes × State)) (f : State → Except Fault (Bytes × State)) :
    Except Fault (Bytes × State) :=
  match x with
  | .error e => .error e
  | .ok (a, s) => match f s with
    | .error e => .error e
    | .ok (b, s') => .ok (a ++ b, s')

def feed (p : Limits) (s : State) : List Token → Except Fault (Bytes × State)
  | [] => .ok ([], s)
  | t :: ts => chain (advance p s t) (fun s' => feed p s' ts)

theorem chain_assoc (x : Except Fault (Bytes × State)) (f g : State → Except Fault (Bytes × State)) :
    chain (chain x f) g = chain x (fun s => chain (f s) g) := by
  cases x with
  | error => rfl
  | ok res =>
    obtain ⟨a, s⟩ := res
    cases hf : f s with
    | error => simp [chain, hf]
    | ok res =>
      obtain ⟨b, s'⟩ := res
      cases hg : g s' <;> simp [chain, hf, hg]

theorem feed_append (p : Limits) (s : State) (xs ys : List Token) :
    feed p s (xs ++ ys) = chain (feed p s xs) (fun s' => feed p s' ys) := by
  induction xs generalizing s with
  | nil =>
    cases e : feed p s ys <;> simp [feed, chain, e]
  | cons x xs ih =>
    simp only [List.cons_append, feed, ih, chain_assoc]

variable {s s' : State} {k : Nat}

theorem advance_iff :
    advance p (start p h k) t = .ok (a, s) ↔
      Step p h t a ∧ a.length ≤ k ∧ s = start p (h ++ a) (k - a.length) := by
  constructor
  · intro eq
    simp only [advance, start] at eq
    by_cases lim : t.size ≤ k
    · simp only [lim, ↓reduceIte] at eq
      cases hb : step? p (retain p.window h) t with
      | none => simp [hb] at eq
      | some b =>
        rw [hb] at eq
        cases eq
        have valid := step_retain.mp (step_iff.mp hb)
        exact ⟨valid, by rwa [valid.size], by simp [start, retain_append, valid.size]⟩
    · simp [lim] at eq
  · rintro ⟨valid, lim, rfl⟩
    have hs := step_iff.mpr (step_retain.mpr valid)
    simp only [advance, start, ← valid.size, ite_eq_left lim, hs, retain_append]

theorem chain_iff {x : Except Fault (Bytes × State)} {f : State → Except Fault (Bytes × State)} :
    chain x f = .ok (out, s') ↔
    ∃ a s b, x = .ok (a, s) ∧ f s = .ok (b, s') ∧ out = a ++ b := by
  cases x with
  | error => simp [chain]
  | ok res =>
    obtain ⟨a, s⟩ := res
    constructor
    · intro eq
      cases e : f s with
      | error => simp [chain, e] at eq
      | ok res =>
        obtain ⟨b, u⟩ := res
        simp only [chain, e, Except.ok.injEq, Prod.mk.injEq] at eq
        obtain ⟨rfl, rfl⟩ := eq
        exact ⟨_, _, _, rfl, e, rfl⟩
    · rintro ⟨_, _, _, he, hf, rfl⟩
      cases he
      simp [chain, hf]

theorem feed_iff :
    feed p (start p h k) ts = .ok (out, s) ↔
      Expands p h ts out ∧ out.length ≤ k ∧ s = start p (h ++ out) (k - out.length) := by
  induction ts generalizing h k out with
  | nil => simp [feed, eq_comm]; rintro rfl; simp
  | cons t ts ih =>
    rw [feed, chain_iff, expands_cons]
    constructor
    · rintro ⟨a, mid, b, ha, hb, rfl⟩
      obtain ⟨sa, la, rfl⟩ := advance_iff.mp ha
      obtain ⟨sb, lb, rfl⟩ := ih.mp hb
      refine ⟨⟨a, b, sa, sb, rfl⟩, by simp only [List.length_append]; omega, ?_⟩
      simp [Nat.sub_sub]
    · rintro ⟨⟨a, b, sa, sb, rfl⟩, lim, rfl⟩
      rw [List.length_append] at lim
      refine ⟨a, _, b, advance_iff.mpr ⟨sa, by omega, rfl⟩, ih.mpr ⟨sb, by omega, ?_⟩, rfl⟩
      simp [Nat.sub_sub]

theorem feed_bounds (run : feed p (start p h k) ts = .ok (out, s)) :
    out.length ≤ k ∧ s.left + out.length = k ∧ s.history.length ≤ p.window := by
  obtain ⟨_, lim, rfl⟩ := feed_iff.mp run
  simp only [start, retain_length]
  omega

/-- Abstract work up to and including the first failed token. A successful
    step charges one dispatch and one scalar replay event per emitted byte.
    A failure charges one dispatch. No tail work is charged after failure. -/
def work (p : Limits) (s : State) : List Token → Nat
  | [] => 0
  | t :: ts => match advance p s t with
    | .error _ => 1
    | .ok (a, u) => 1 + a.length + work p u ts

theorem work_bound (p : Limits) (h : Bytes) (k : Nat) (ts : List Token) :
    work p (start p h k) ts ≤ 2*k + 1 := by
  induction ts generalizing h k with
  | nil => simp [work]
  | cons t ts ih =>
    rw [work]
    cases e : advance p (start p h k) t with
    | error => simp
    | ok res =>
      obtain ⟨a, u⟩ := res
      obtain ⟨valid, lim, rfl⟩ := advance_iff.mp e
      have bound := ih (h ++ a) (k - a.length)
      have pos := valid.positive
      change 1 + a.length + work p _ ts ≤ _
      omega

theorem work_success (run : feed p (start p h k) ts = .ok (out, s)) :
    work p (start p h k) ts = ts.length + out.length := by
  induction ts generalizing h k out with
  | nil =>
    obtain ⟨v, _⟩ := feed_iff.mp run
    simp [expands_nil.mp v, work]
  | cons t ts ih =>
    rw [feed] at run
    obtain ⟨a, u, b, ha, hb, rfl⟩ := chain_iff.mp run
    obtain ⟨_, _, rfl⟩ := advance_iff.mp ha
    simp only [work, ha, ih hb, List.length_cons, List.length_append]
    omega

end RCompress.LZ
