import RCompress.Core.Bytes

namespace RCompress.Wire

inductive Gate (σ α : Type) where
  | need (s : σ)
  | accept (x : α)
  | reject
  deriving Repr, BEq

structure Scanner (σ α : Type) where
  start : Gate σ α
  next : σ → UInt8 → Gate σ α

namespace Scanner
variable {σ α : Type}

def feed (p : Scanner σ α) (s : Gate σ α) : Bytes → Gate σ α × Bytes
  | [] => (s,[])
  | x::xs => match s with
    | .need t => feed p (p.next t x) xs
    | _ => (s,x::xs)

def finish : Gate σ α × Bytes → Option (α × Bytes)
  | (.accept x,rest) => some (x,rest)
  | _ => none

def fromState (p : Scanner σ α) (s : Gate σ α) (xs : Bytes) := finish (p.feed s xs)
def read (p : Scanner σ α) : ByteReader α := fromState p p.start

def calls (p : Scanner σ α) (s : Gate σ α) : Bytes → Nat
  | [] => 0
  | x::xs => match s with
    | .need t => calls p (p.next t x) xs + 1
    | _ => 0

theorem accepted (p : Scanner σ α) (x : α) (xs : Bytes) :
    p.feed (.accept x) xs = (.accept x,xs) := by cases xs <;> rfl

theorem rejected (p : Scanner σ α) (xs : Bytes) :
    p.feed .reject xs = (.reject,xs) := by cases xs <;> rfl

theorem need_cons (p : Scanner σ α) (s : σ) (x : UInt8) (xs : Bytes) :
    p.feed (.need s) (x::xs) = p.feed (p.next s x) xs := rfl

theorem resume (p : Scanner σ α) (s : Gate σ α) (xs ys : Bytes) :
    p.feed s (xs++ys) =
      let (next,rest) := p.feed s xs
      p.feed next (rest++ys) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    cases s with
    | need t => exact ih _
    | _ => rfl

theorem exhausted {p : Scanner σ α} {s : Gate σ α} {xs : Bytes} {t : σ} {tail : Bytes}
    (more : p.feed s xs = (.need t,tail)) : tail = [] := by
  induction xs generalizing s with
  | nil => cases more;rfl
  | cons b bs ih =>
    cases s with
    | need u => exact ih more
    | _ => simp [feed] at more

theorem cost (p : Scanner σ α) (s : Gate σ α) (xs : Bytes) :
    p.calls s xs + (p.feed s xs).2.length = xs.length := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    cases s with
    | need t =>
      change p.calls (p.next t x) xs+1+(p.feed (p.next t x) xs).2.length = xs.length+1
      have := ih (p.next t x);omega
    | _ => simp [calls,feed]

theorem accepted_iff {p : Scanner σ α} {s : Gate σ α} {xs tail : Bytes} {x : α} :
    p.fromState s xs = some (x,tail) ↔ p.feed s xs = (.accept x,tail) := by
  rw [fromState]
  cases p.feed s xs with
  | mk a r => cases a <;> simp [finish]

theorem continuation (p : Scanner σ α) (s : Gate σ α) (xs ys : Bytes) :
    p.fromState s (xs++ys) =
      let (next,rest) := p.feed s xs
      p.fromState next (rest++ys) := by
  rw [fromState,resume];rfl

theorem accept_eq (p : Scanner σ α) (x : α) (xs : Bytes) :
    p.fromState (.accept x) xs = some (x,xs) := by rw [fromState,accepted];rfl

theorem reject_eq (p : Scanner σ α) (xs : Bytes) :
    p.fromState .reject xs = none := by rw [fromState,rejected];rfl

theorem need_eq (p : Scanner σ α) (s : σ) (x : UInt8) (xs : Bytes) :
    p.fromState (.need s) (x::xs) = p.fromState (p.next s x) xs := rfl

theorem append_ok {p : Scanner σ α} {s : Gate σ α} {xs tail : Bytes} {x : α}
    (read : p.fromState s xs = some (x,tail)) (ys : Bytes) :
    p.fromState s (xs++ys) = some (x,tail++ys) := by
  rw [continuation,accepted_iff.mp read]
  exact accept_eq ..

end Scanner
end RCompress.Wire
