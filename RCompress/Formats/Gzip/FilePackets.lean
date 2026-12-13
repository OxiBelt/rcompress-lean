import RCompress.Formats.Gzip.MemberFuture

namespace RCompress.Gzip.Incremental
open Envelope

inductive Position where
  | between (left : Nat)
  | active (s : State)

def start (k : Nat) := Position.active (initial k)

def Position.valid : Position → Prop
  | .between _ => True
  | .active s => wrapper.machine.valid s ∧ completion s [] = none

def Position.future : Position → Bytes → Option Bytes
  | .between k,xs => rest k xs
  | .active s,xs => completion s xs

def Position.final : Position → Bool
  | .between _ => true
  | .active _ => false

abbrev Step := Except Fault (Bytes × Position)

def Step.valid : Step → Prop
  | .error _ => True
  | .ok (_,next) => next.valid

def Step.future (step : Step) (ys : Bytes) :=
  match step with
  | .error _ => none
  | .ok (out,next) => (next.future ys).map (out++·)

theorem start_ok (k : Nat) : (start k).valid := by
  refine ⟨wrapper.machine.started k,?_⟩
  rw [completion_eq,decode,ite_eq_left rfl]

theorem shrinks {xs out tail : Bytes} {k n : Nat} (done : feed (initial k) xs = .done out n tail) :
    tail.length + 20 ≤ xs.length := by
  obtain ⟨_,read⟩ := member.mp (show (feed (initial k) xs).extract = some (out,n,tail) by rw [done];rfl)
  obtain ⟨_,_,ok,rfl⟩ := member_iff.mp read
  have := ok.bound
  rw [List.length_append];omega

/-- Finish as many whole members as fit. Keep a reversed accumulator
    so a packet containing many empty members needs no nested returns. -/
def fresh (k : Nat) (rev xs : Bytes) : Step :=
  if xs = [] then .ok (rev.reverse,.between k)
  else
    match _got : feed (initial k) xs with
    | .error why => .error why
    | .more out next => .ok (rev.reverse++out,.active next)
    | .done out n tail => fresh n (out.reverse++rev) tail
termination_by xs.length
decreasing_by have := shrinks _got;omega

theorem preserved {s t : State} {xs out : Bytes} (ok : wrapper.machine.valid s)
    (hit : feed s xs = .more out t) : (Position.active t).valid :=
  ⟨continuation ok hit,incomplete ok hit⟩

theorem fresh_spec (k : Nat) (rev xs : Bytes) :
    (fresh k rev xs).valid ∧ ∀ ys, (fresh k rev xs).future ys =
      (rest k (xs++ys)).map (rev.reverse++·) := by
  rw [fresh]
  split
  next nil => subst xs;exact ⟨trivial,fun _ => rfl⟩
  next live =>
    have ok : wrapper.machine.valid (initial k) := wrapper.machine.started k
    have eq (ys : Bytes) : rest k (xs++ys) = continueWith (feed (initial k) xs) ys := by
      rw [nonempty k _ (by simp [live]),complete_more ok]
    split
    next why hit => exact ⟨trivial,fun ys => by rw [eq,hit];rfl⟩
    next out next hit =>
      refine ⟨preserved ok hit,?_⟩
      intro ys
      rw [eq,hit,Step.future,Position.future,continueWith]
      cases completion next ys <;> simp [List.append_assoc]
    next out left tail hit =>
      obtain ⟨safe,future⟩ := fresh_spec left (out.reverse++rev) tail
      refine ⟨safe,?_⟩
      intro ys
      rw [future,eq,hit,continueWith]
      cases rest left (tail++ys) <;> simp [List.append_assoc]
termination_by xs.length
decreasing_by
  have : _ := shrinks (by assumption)
  omega

def advance (s : Position) (xs : Bytes) : Step :=
  match s with
  | .between k => fresh k [] xs
  | .active state =>
    match feed state xs with
    | .error why => .error why
    | .more out next => .ok (out,.active next)
    | .done out k tail => fresh k out.reverse tail

theorem advance_spec {s : Position} (ok : s.valid) (xs : Bytes) :
    (advance s xs).valid ∧ ∀ ys, (advance s xs).future ys = s.future (xs++ys) := by
  cases s with
  | between k =>
    obtain ⟨safe,eq⟩ := fresh_spec k [] xs
    exact ⟨safe,fun ys => by simpa [Position.future,advance] using eq ys⟩
  | active state =>
    obtain ⟨safe,_⟩ := ok
    rw [advance]
    cases hit : feed state xs with
    | error =>
      exact ⟨trivial,fun ys => by rw [Position.future,complete_more safe,hit];rfl⟩
    | more out next =>
      exact ⟨preserved safe hit,fun ys => by rw [Position.future,complete_more safe,hit];rfl⟩
    | done out left tail =>
      obtain ⟨live,eq⟩ := fresh_spec left out.reverse tail
      refine ⟨live,?_⟩
      intro ys
      rw [Position.future,complete_more safe,hit]
      simpa [continueWith] using eq ys

end RCompress.Gzip.Incremental
