import RCompress.Formats.Deflate.PacketDecoder

namespace RCompress.Envelope

inductive Fault where
  | header
  | data (why : LZ.Flow.Failure)
  | trailer
  deriving BEq, Repr

inductive Result (σ : Type) where
  | error (why : Fault)
  | more (out : Bytes) (state : σ)
  | done (out : Bytes) (left : Nat) (suffix : Bytes)
  deriving BEq, Repr

namespace Result
variable {σ τ : Type}

def map (f : σ → τ) : Result σ → Result τ
  | .error why => .error why
  | .more out s => .more out (f s)
  | .done out k tail => .done out k tail

def view := @map σ Unit (fun _ => ())

def add (before : Bytes) : Result σ → Result σ
  | .error why => .error why
  | .more out s => .more (before++out) s
  | .done out k tail => .done (before++out) k tail

def after (f : σ → Bytes → Result σ) (xs : Bytes) : Result σ → Result σ
  | .error why => .error why
  | .more out s => (f s xs).add out
  | .done out k tail => .done out k (tail++xs)

def extract : Result σ → Option (Bytes × Nat × Bytes)
  | .done out k tail => some (out,k,tail)
  | _ => none

theorem view_add (x : Result σ) (bs : Bytes) :
    (x.add bs).view = x.view.add bs := by cases x <;> rfl

theorem add_nil (x : Result σ) : x.add [] = x := by cases x <;> simp [add]

theorem add_more (x : Result σ) (a b : Bytes) :
    (x.add b).add a = x.add (a++b) := by cases x <;> simp [add,List.append_assoc]

theorem add_after (x : Result σ) (a b : Bytes) (f : σ → Bytes → Result σ) :
    (x.add a).after f b = (x.after f b).add a := by
  cases x with
  | more out s => exact (add_more (f s b) a out).symm
  | _ => rfl

theorem view_map (f : σ → τ) (x : Result σ) : (x.map f).view = x.view := by cases x <;> rfl
theorem view_extract (x : Result σ) : x.view.extract = x.extract := by cases x <;> rfl
theorem map_extract (f : σ → τ) (x : Result σ) : (x.map f).extract = x.extract := by cases x <;> rfl

end Result

structure Processor (σ : Type) where
  feed : σ → Bytes → Result σ
  valid : σ → Prop
  keep : ∀ {s xs out t}, valid s → feed s xs = .more out t → valid t
  balance : ∀ {s}, valid s → ∀ xs ys,
    (feed s (xs++ys)).view = ((feed s xs).after feed ys).view

namespace Processor
variable {σ : Type} {p : Processor σ} {s : σ}

def consume (p : Processor σ) (s : σ) : List Bytes → Result σ
  | [] => p.feed s []
  | xs::rest =>
    match p.feed s xs with
    | .error why => .error why
    | .more out t => (p.consume t rest).add out
    | .done out k tail => .done out k (tail++rest.flatten)

theorem packets (ok : p.valid s) (chunks : List Bytes) :
    (p.consume s chunks).view = (p.feed s chunks.flatten).view := by
  induction chunks generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [consume,List.flatten_cons,p.balance ok]
    cases h : p.feed s x with
    | more out t =>
      dsimp only [Result.after]
      rw [Result.view_add,Result.view_add,ih (p.keep ok h)]
    | _ => rfl

theorem complete (ok : p.valid s) (chunks : List Bytes) :
    (p.consume s chunks).extract = (p.feed s chunks.flatten).extract := by
  rw [← Result.view_extract,packets ok,Result.view_extract]

end Processor
end RCompress.Envelope
