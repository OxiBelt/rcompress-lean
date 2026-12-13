import RCompress.Core.ScanBind

namespace RCompress.Wire

/-- An input value initializes a field. Once initialized, the byte
    step only needs that field's explicit state. -/
structure Relay (σ α β : Type) where
  enter : α → Gate σ β
  next : σ → UInt8 → Gate σ β

namespace Relay
variable {σ τ α β γ : Type}

def scanner (a : Relay σ α β) (x : α) : Scanner σ β := ⟨a.enter x,a.next⟩
def read (a : Relay σ α β) (x : α) := (a.scanner x).read

def fromScanner (p : Scanner σ β) : Relay σ Unit β := ⟨fun _ => p.start,p.next⟩

def shift (s : Gate τ γ) : Gate (σ ⊕ τ) γ := match s with
  | .need z => .need (.inr z)
  | .accept y => .accept y
  | .reject => .reject

def dispatch (b : Relay τ β γ) : Gate σ β → Gate (σ ⊕ τ) γ
  | .need z => .need (.inl z)
  | .accept y => shift (b.enter y)
  | .reject => .reject

def seq (a : Relay σ α β) (b : Relay τ β γ) : Relay (σ ⊕ τ) α γ where
  enter x := dispatch b (a.enter x)
  next s u := match s with
    | .inl z => dispatch b (a.next z u)
    | .inr z => shift (b.next z u)

theorem second (a : Relay σ α β) (b : Relay τ β γ) (x : α) (y : β) (s : Gate τ γ) (xs : Bytes) :
    ((a.seq b).scanner x).fromState (shift s) xs = (b.scanner y).fromState s xs := by
  induction xs generalizing s with
  | nil => cases s <;> rfl
  | cons u us ih =>
    cases s with
    | need z => exact ih (b.next z u)
    | _ => rfl

theorem first (a : Relay σ α β) (b : Relay τ β γ) (x : α) (s : Gate σ β) (xs : Bytes) :
    ((a.seq b).scanner x).fromState (dispatch b s) xs =
      ((a.scanner x).fromState s xs).bind fun (y,tail) => b.read y tail := by
  induction xs generalizing s with
  | nil =>
    cases s with
    | accept y => exact second a b x y _ _
    | _ => rfl
  | cons u us ih =>
    cases s with
    | need z => exact ih (a.next z u)
    | accept y => exact second a b x y _ _
    | reject => rfl

theorem read_seq (a : Relay σ α β) (b : Relay τ β γ) (x : α) (xs : Bytes) :
    (a.seq b).read x xs = (a.read x xs).bind fun (y,tail) => b.read y tail :=
  first a b x (a.enter x) xs

theorem same (a : Relay σ α β) (b : Relay τ β γ) (x : α) :
    (a.seq b).read x = ((a.scanner x).bind b.scanner).read := by
  funext xs;rw [read_seq,Scanner.read_bind];rfl

theorem read_iff {a : Relay σ α β} {b : Relay τ β γ} {x : α} {z : γ} {xs rest : Bytes} :
    (a.seq b).read x xs = some (z,rest) ↔
    ∃ y tail, a.read x xs = some (y,tail) ∧ b.read y tail = some (z,rest) := by
  rw [read_seq,Option.bind_eq_some_iff];simp

def wrap (x : α) : Gate σ β → Gate (α × σ) β
  | .need s => .need (x,s)
  | .reject => .reject
  | .accept y => .accept y

def localize (f : α → Scanner σ β) : Relay (α × σ) α β where
  enter x := wrap x (f x).start
  next s b := wrap s.1 ((f s.1).next s.2 b)

theorem local_read (f : α → Scanner σ β) (x : α) (xs : Bytes) :
    (localize f).read x xs = (f x).read xs := by
  have go (s : Gate σ β) (bs : Bytes) :
      ((localize f).scanner x).fromState (wrap x s) bs = (f x).fromState s bs := by
    induction bs generalizing s with
    | nil => cases s <;> rfl
    | cons b bs ih =>
      cases s with
      | need t => exact ih ((f x).next t b)
      | _ => rfl
  exact go (f x).start xs

def optional (test : α → Bool) (p : Relay σ α α) : Relay σ α α where
  enter x := if test x then p.enter x else .accept x
  next := p.next

theorem optional_read (test : α → Bool) (p : Relay σ α α) (x : α) (xs : Bytes) :
    (optional test p).read x xs = if test x then p.read x xs else some (x,xs) := by
  cases hit : test x with
  | true => simp [hit,read,optional,scanner]
  | false =>
    have start : ((optional test p).scanner x).start = .accept x := by simp [optional,scanner,hit]
    rw [read,Scanner.read,start,Scanner.accept_eq];rfl

end Relay
end RCompress.Wire
