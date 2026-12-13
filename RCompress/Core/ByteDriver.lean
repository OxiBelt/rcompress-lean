import RCompress.Core.ByteScan

namespace RCompress.Wire

/-- A positive-length scanner consumes one event, produces a chunk
    and transfers ownership of the continuation state. -/
structure Driver (S σ : Type) where
  reader : S → Scanner σ (S × Bytes)
  active : ∀ s, ∃ t, (reader s).start = .need t
  done : S → Bool

namespace Driver
variable {S σ : Type}

inductive Cursor (S σ : Type) where
  | fresh (s : S)
  | pending (s : S) (x : σ)

def settle (s : S) : Gate σ (S × Bytes) → Option (Cursor S σ × Bytes)
  | .accept (t,ys) => some (.fresh t,ys)
  | .need x => some (.pending s x,[])
  | .reject => none

def startByte (p : Driver S σ) (s : S) (b : UInt8) :=
  match (p.reader s).start with
  | .need x => settle s ((p.reader s).next x b)
  | _ => none

def step (p : Driver S σ) : Cursor S σ → UInt8 → Option (Cursor S σ × Bytes)
  | .fresh s,b => startByte p s b
  | .pending s x,b => settle s ((p.reader s).next x b)

def feed (p : Driver S σ) (c : Cursor S σ) : Bytes → Option (Cursor S σ × Bytes)
  | [] => some (c,[])
  | b::bs => do
    let (c',a) ← p.step c b
    let (t,z) ← p.feed c' bs
    some (t,a++z)

def atEnd (p : Driver S σ) : Cursor S σ → Bool
  | .fresh s => p.done s
  | .pending .. => false

def finish (p : Driver S σ) (c : Cursor S σ) (xs : Bytes) : Option Bytes := do
  let (t,ys) ← p.feed c xs
  if p.atEnd t then some ys else none

def consume (p : Driver S σ) (s : S) := p.finish (.fresh s)

variable {p : Driver S σ} {c : Cursor S σ} {s : S} {xs out : Bytes}

theorem nil (p : Driver S σ) (s : S) :
    p.consume s [] = if p.done s then some [] else none := rfl

theorem step_iff {b : UInt8} :
    p.finish c (b::xs) = some out ↔
      ∃ t a z, p.step c b = some (t,a) ∧ p.finish t xs = some z ∧ out = a++z := by
  simp only [finish,feed,Option.bind_eq_bind,Option.bind_eq_some_iff,
    Prod.exists,Option.some.injEq]
  grind

theorem event_iff (b : UInt8) :
    p.consume s (b::xs) = some out ↔
    ∃ t a tail z, (p.reader s).read (b::xs) = some ((t,a),tail) ∧
      p.consume t tail = some z ∧ out = a++z := by
  have advance (v : Gate σ (S × Bytes)) (bs : Bytes) :
      (∃ t a z, settle s v = some (t,a) ∧ p.finish t bs = some z ∧ out = a++z) ↔
      ∃ t a tail z, (p.reader s).fromState v bs = some ((t,a),tail) ∧
        p.consume t tail = some z ∧ out = a++z := by
    induction bs generalizing v with
    | nil =>
      cases v with
      | accept pair =>
        obtain ⟨t,a⟩ := pair
        simp [settle,Scanner.accept_eq,consume,and_assoc]
      | reject => simp [settle,Scanner.reject_eq]
      | need x => simp [settle,finish,feed,atEnd,Scanner.fromState,Scanner.feed,Scanner.finish,and_assoc]
    | cons x xs ih =>
      cases v with
      | accept pair =>
        obtain ⟨t,a⟩ := pair
        simp [settle,Scanner.accept_eq,consume,and_assoc]
      | reject => simp [settle,Scanner.reject_eq]
      | need q =>
        rw [Scanner.need_eq]
        have more : (∃ t a z, settle (σ := σ) s (.need q) = some (t,a) ∧
            p.finish t (x::xs) = some z ∧ out = a++z) ↔
            p.finish (.pending s q) (x::xs) = some out := by simp [settle,and_assoc]
        rw [more,step_iff,step]
        exact ih _
  obtain ⟨q,eq⟩ := p.active s
  rw [consume,step_iff,step,startByte,eq,Scanner.read,eq,Scanner.need_eq]
  exact advance _ _

theorem progress {t : S} {ys rest : Bytes}
    (got : (p.reader s).read xs = some ((t,ys),rest)) : rest.length < xs.length := by
  obtain ⟨q,initial⟩ := p.active s
  have read := Scanner.accepted_iff.mp got
  have cost := Scanner.cost (p.reader s) (p.reader s).start xs
  rw [read] at cost
  cases xs with
  | nil => rw [initial,Scanner.feed] at read;cases read
  | cons x xs =>
    rw [initial,Scanner.calls] at cost
    dsimp only at cost
    rw [List.length_cons] at cost ⊢
    omega

theorem feed_append (p : Driver S σ) (c : Cursor S σ) (xs ys : Bytes) :
    p.feed c (xs++ys) = (do
      let (s,a) ← p.feed c xs
      let (t,b) ← p.feed s ys
      some (t,a++b)) := by
  induction xs generalizing c with
  | nil =>
    simp only [List.nil_append,feed,Option.bind_eq_bind,Option.bind_some]
    cases p.feed c ys with
    | none => rfl
    | some v => cases v;rfl
  | cons x xs ih =>
    rw [List.cons_append,feed,feed]
    cases p.step c x with
    | none => rfl
    | some v =>
      obtain ⟨s,a⟩ := v
      simp only [Option.bind_eq_bind,Option.bind_some,ih]
      cases p.feed s xs with
      | none => rfl
      | some v =>
        obtain ⟨u,d⟩ := v
        simp only [Option.bind_some]
        cases p.feed u ys <;> simp [List.append_assoc]

end Driver
end RCompress.Wire
