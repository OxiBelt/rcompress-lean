import RCompress.Pipeline.Processor
import RCompress.Core.ByteScan

namespace RCompress.Envelope
open Wire

inductive Port (σ α τ : Type) where
  | scan (q : Gate σ α) (left : Nat)
  | run (s : τ)

structure Setup (σ α τ : Type) where
  header : Scanner σ α
  body : Processor τ
  enter : α → Nat → τ
  ready : ∀ x k, body.valid (enter x k)

namespace Setup
variable {σ α τ : Type}

def initial (p : Setup σ α τ) (k : Nat) : Port σ α τ := .scan p.header.start k

def valid (p : Setup σ α τ) : Port σ α τ → Prop
  | .scan .. => True
  | .run s => p.body.valid s

def finish (p : Setup σ α τ) (k : Nat) : Gate σ α × Bytes → Result (Port σ α τ)
  | (.reject,_) => .error .header
  | (.need q,_) => .more [] (.scan (.need q) k)
  | (.accept x,tail) => (p.body.feed (p.enter x k) tail).map Port.run

def feed (p : Setup σ α τ) (s : Port σ α τ) (xs : Bytes) :=
  match s with
  | .scan q k => p.finish k (p.header.feed q xs)
  | .run v => (p.body.feed v xs).map Port.run

variable {p : Setup σ α τ} {s t : Port σ α τ} {xs out : Bytes} {k : Nat}

theorem valid_after {u : τ} (ok : p.body.valid u)
    (hit : (p.body.feed u xs).map Port.run = .more out t) : p.valid t := by
  cases got : p.body.feed u xs with
  | more =>
    rw [got,Result.map] at hit
    cases hit;exact p.body.keep ok got
  | _ => rw [got] at hit;contradiction

theorem keep (ok : p.valid s) (hit : p.feed s xs = .more out t) : p.valid t := by
  cases s with
  | run v => exact valid_after ok hit
  | scan q k =>
    rw [feed] at hit
    cases got : p.header.feed q xs with
    | mk g rest =>
      rw [got] at hit
      cases g with
      | need u => rw [finish] at hit;cases hit;trivial
      | accept x => exact valid_after (p.ready x k) hit
      | reject => contradiction

theorem transfer (p : Setup σ α τ) (x : Result τ) (ys : Bytes) :
    ((x.map Port.run).after p.feed ys).view = (x.after p.body.feed ys).view := by
  cases x with
  | more out next =>
    rw [Result.map,Result.after,feed,Result.view_add,Result.view_map,Result.after,Result.view_add]
  | _ => rfl

theorem balance (ok : p.valid s) (xs ys : Bytes) :
    (p.feed s (xs++ys)).view = ((p.feed s xs).after p.feed ys).view := by
  cases s with
  | run v =>
    rw [feed,feed,Result.view_map,transfer]
    exact p.body.balance ok _ _
  | scan q k =>
    rw [feed,feed,Scanner.resume]
    cases got : p.header.feed q xs with
    | mk g rest =>
      cases g with
      | reject => simp [Scanner.rejected,finish,Result.after]
      | need u =>
        have empty := Scanner.exhausted got
        subst rest
        simp [finish,Result.after,feed,Result.add_nil]
      | accept x =>
        simp only [Scanner.accepted,finish,Result.view_map,transfer]
        exact p.body.balance (p.ready x k) _ _

def processor (p : Setup σ α τ) : Processor (Port σ α τ) :=
  ⟨p.feed,p.valid,keep,balance⟩

theorem started (p : Setup σ α τ) (k : Nat) : p.processor.valid (p.initial k) := trivial

theorem whole (p : Setup σ α τ) (k : Nat) (xs : Bytes) :
    (p.feed (p.initial k) xs).extract =
      (p.header.read xs).bind (fun (x,tail) => (p.body.feed (p.enter x k) tail).extract) := by
  rw [initial,feed,Scanner.read,Scanner.fromState]
  cases p.header.feed p.header.start xs with
  | mk gate rest =>
    cases gate with
    | accept x => exact Result.map_extract _ _
    | _ => rfl

end Setup
end RCompress.Envelope
