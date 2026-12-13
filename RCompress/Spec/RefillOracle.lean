import RCompress.Algorithms.Refill

namespace RCompress.Wire.Machine
variable {σ α : Type}

def Result.waiting : Result σ α → Bool
  | .more .. => true
  | _ => false

namespace Refill

structure Problem (σ α : Type) where
  reader : Machine σ α
  limit : Nat
  start : Cursor σ
  input : Bytes

namespace Problem

def result (p : Problem σ α) (i : Nat) := p.reader.reference p.start (p.input.take i)
def active (p : Problem σ α) (i : Nat) := i < p.input.length ∧ (p.result i).waiting = true

def retained (p : Problem σ α) (i : Nat) :=
  (p.reader.drain p.start.state (p.start.pending ++ unpack (p.input.take i))).rest.length

/-- Independent policy class. Stage an integral number of bytes before
    draining the reader, and never exceed the logical reservoir. -/
structure Legal (p : Problem σ α) (i j : Nat) : Prop where
  open_ : p.active i
  advances : i < j
  within : j ≤ p.input.length
  cap : j-i ≤ max 1 p.limit
  space : p.retained i + 8*(j-i) ≤ 64

inductive Path (p : Problem σ α) : Nat → Nat → Prop where
  | origin : Path p 0 0
  | more {q i j} : Path p q i → Legal p i j → Path p (q+1) j

def front (p : Problem σ α) (i : Nat) :=
  min p.input.length (i+room p.limit (p.retained i))

def reach (p : Problem σ α) : Nat → Nat
  | 0 => 0
  | n+1 => p.front (p.reach n)

variable {p : Problem σ α} {i j q : Nat}

theorem backlog (p : Problem σ α) (i j : Nat) (le : i ≤ j) :
    p.retained j ≤ p.retained i + 8*(j-i) := by
  let v := p.reader.drain p.start.state (p.start.pending++unpack (p.input.take i))
  let tail := (p.input.drop i).take (j-i)
  have eq : p.input.take j = p.input.take i ++ tail := by
    unfold tail;rw [← List.take_add,Nat.add_sub_of_le le]
  have h := (p.reader.drained v.state (v.rest++unpack tail)).2
  rw [List.length_append,unpack_length] at h
  have size : tail.length ≤ j-i := by simp [tail];omega
  rw [retained,eq,unpack_append,← List.append_assoc,concatenated]
  change (p.reader.drain v.state (v.rest++unpack tail)).rest.length ≤ v.rest.length + _
  omega

theorem ordered (p : Problem σ α) (i j : Nat) (le : i ≤ j) :
    p.front i ≤ p.front j := by
  have := backlog p i j le
  unfold front room;omega

theorem earlier (le : i ≤ j) (active : p.active j) : p.active i := by
  have live := active.1
  refine ⟨by omega,?_⟩
  have eq : p.input.take j = p.input.take i ++ (p.input.drop i).take (j-i) := by
    rw [← List.take_add,Nat.add_sub_of_le le]
  have later := active.2
  rw [result,eq,resume] at later
  rw [result]
  cases hit : p.reader.reference p.start (p.input.take i) <;> simp [hit,Result.follow,Result.waiting] at *

theorem possible (fits : p.reader.Fits) (live : p.active i) : p.Legal i (p.front i) := by
  have bound : p.retained i ≤ 56 := by
    have wait := live.2
    rw [result,reference,finish] at wait
    split at wait
    · contradiction
    split at wait
    next short =>
      have := fits (p.reader.drain p.start.state (p.start.pending++unpack (p.input.take i))).state
      unfold retained;omega
    next => contradiction
  have now := live.1
  refine ⟨live,?_,?_,?_,?_⟩ <;> unfold front room <;> omega

theorem Path.bound (h : p.Path q i) : i ≤ p.reach q := by
  induction h with
  | origin => exact Nat.le_refl _
  | @more q i j _ step ih =>
    rw [reach]
    apply Nat.le_trans _ (p.ordered i _ ih)
    have := step.within
    have := step.cap
    have := step.space
    unfold front room;omega

end Problem
end Refill
end RCompress.Wire.Machine
