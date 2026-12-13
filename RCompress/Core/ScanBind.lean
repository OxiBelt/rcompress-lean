import RCompress.Core.ByteScan

namespace RCompress.Wire.Scanner
variable {σ τ α β : Type}

abbrev Both (σ α τ : Type) := σ ⊕ (α × τ)

def right (x : α) : Gate τ β → Gate (Both σ α τ) β
  | .accept y => .accept y
  | .reject => .reject
  | .need t => .need (.inr (x,t))

def left (f : α → Scanner τ β) : Gate σ α → Gate (Both σ α τ) β
  | .need s => .need (.inl s)
  | .accept x => right x (f x).start
  | .reject => .reject

/-- Transfer to the dependent reader on the very byte that completes
    the first field. The second field may be absent. -/
def bind (p : Scanner σ α) (f : α → Scanner τ β) : Scanner (Both σ α τ) β where
  start := left f p.start
  next s b := match s with
    | .inl a => left f (p.next a b)
    | .inr (x,t) => right x ((f x).next t b)

theorem in_right (p : Scanner σ α) (f : α → Scanner τ β) (x : α)
    (t : Gate τ β) (xs : Bytes) :
    (p.bind f).fromState (right x t) xs = (f x).fromState t xs := by
  induction xs generalizing t with
  | nil => cases t <;> rfl
  | cons b bs ih => cases t with
    | need s => exact ih _
    | _ => rfl

theorem in_left (p : Scanner σ α) (f : α → Scanner τ β) (s : Gate σ α) (xs : Bytes) :
    (p.bind f).fromState (left f s) xs =
      (p.fromState s xs).bind (fun (x,tail) => (f x).read tail) := by
  induction xs generalizing s with
  | nil =>
    cases s with
    | accept x => exact in_right p f x _ _
    | _ => rfl
  | cons b bs ih =>
    cases s with
    | accept x => exact in_right p f x _ _
    | need t => exact ih _
    | reject => rfl

theorem read_bind (p : Scanner σ α) (f : α → Scanner τ β) (xs : Bytes) :
    (p.bind f).read xs = (p.read xs).bind (fun (x,tail) => (f x).read tail) :=
  in_left p f p.start xs

theorem bind_iff {p : Scanner σ α} {f : α → Scanner τ β} {xs rest : Bytes} {y : β} :
    (p.bind f).read xs = some (y,rest) ↔
    ∃ x tail, p.read xs = some (x,tail) ∧ (f x).read tail = some (y,rest) := by
  rw [read_bind,Option.bind_eq_some_iff];simp

def stop (x : Option α) : Scanner σ α where
  start := match x with | some v => .accept v | none => .reject
  next _ _ := .reject

theorem read_stop (x : Option α) (xs : Bytes) :
    (stop (σ := σ) x).read xs = x.map (·,xs) := by
  cases x <;> simp [read,stop,reject_eq,accept_eq]

def optional (enabled : Bool) (p : Scanner σ α) (x : α) :=
  if enabled then p else stop (some x)

theorem read_optional (enabled : Bool) (p : Scanner σ α) (x : α) (xs : Bytes) :
    (optional enabled p x).read xs = if enabled then p.read xs else some (x,xs) := by
  cases enabled <;> simp [optional,read_stop]

end RCompress.Wire.Scanner
