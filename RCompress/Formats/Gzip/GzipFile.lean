import RCompress.Formats.Gzip.FilePackets
import RCompress.Cost.EnvelopeSpace

namespace RCompress.Gzip.Incremental
open Envelope

def finish (s : Position) := if s.final then some ([] : Bytes) else none

def collect (s : Position) : List Bytes → Option Bytes
  | [] => finish s
  | xs::more =>
    match advance s xs with
    | .error _ => none
    | .ok (out,next) => (collect next more).map (out++·)

def decode (k : Nat) (chunks : List Bytes) := collect (start k) chunks

theorem stop {p : Position} (ok : p.valid) : finish p = p.future [] := by
  cases p with
  | between => rfl
  | active s => exact ok.2.symm

theorem collect_ok {p : Position} (ok : p.valid) (chunks : List Bytes) :
    collect p chunks = p.future chunks.flatten := by
  induction chunks generalizing p with
  | nil => exact stop ok
  | cons x xs ih =>
    obtain ⟨valid,next⟩ := advance_spec ok x
    rw [collect,List.flatten_cons,← next]
    cases h : advance p x with
    | error => rfl
    | ok res =>
      obtain ⟨out,q⟩ := res
      rw [h] at valid
      dsimp only [Step.future]
      rw [ih valid]

theorem identical (k : Nat) (chunks : List Bytes) : decode k chunks = Gzip.decode k chunks.flatten :=
  (collect_ok (start_ok k) _).trans (completion_eq k _)

theorem exact {chunks : List Bytes} {out : Bytes} {k : Nat} :
    decode k chunks = some out ↔ out.length ≤ k ∧ File out chunks.flatten := by
  rw [identical,decode_iff]

def Position.budget : Position → Nat
  | .active s => Wrapper.credit s
  | .between k => k

def Step.charge (n k : Nat) : Step → Prop
  | .error _ => True
  | .ok (out,next) => out.length+next.budget = k ∧ out.length ≤ 1032*n

theorem fresh_cap (k : Nat) (rev xs : Bytes) {out : Bytes} {q : Position}
    (hit : fresh k rev xs = .ok (out,q)) :
    out.length+q.budget = rev.length+k ∧ out.length ≤ rev.length+1032*xs.length := by
  rw [fresh] at hit
  split at hit
  next empty =>
    cases hit;subst xs;simp [Position.budget]
  next =>
    have good := Wrapper.charged wrapper (s := initial k) (wrapper.machine.started k) xs
    change Charge Wrapper.credit k xs.length (feed (initial k) xs) at good
    split at hit
    next => contradiction
    next data state got =>
      cases hit;rw [got,Charge] at good
      rw [List.length_append,List.length_reverse,Position.budget];omega
    next data left tail got =>
      rw [got,Charge] at good
      have restBound := fresh_cap left (data.reverse++rev) tail hit
      rw [List.length_append,List.length_reverse] at restBound
      omega
termination_by xs.length
decreasing_by have := shrinks (by assumption);omega

theorem bound {s : Position} (ok : s.valid) (xs : Bytes) :
    Step.charge xs.length s.budget (advance s xs) := by
  cases s with
  | between k =>
    rw [advance,Position.budget]
    cases hit : fresh k [] xs with
    | error => trivial
    | ok z =>
      obtain ⟨data,next⟩ := z
      simpa [Step.charge] using fresh_cap _ _ _ hit
  | active s =>
    have claim := Wrapper.charged wrapper (s := s) ok.1 xs
    change Charge Wrapper.credit (Wrapper.credit s) xs.length (feed s xs) at claim
    rw [advance,Position.budget]
    cases got : feed s xs with
    | error => trivial
    | more =>
      rw [got] at claim
      exact claim
    | done out left tail =>
      rw [got,Charge] at claim
      dsimp only
      cases hit : fresh left out.reverse tail with
      | error => trivial
      | ok z =>
        obtain ⟨bytes,next⟩ := z
        have := fresh_cap _ _ _ hit
        rw [List.length_reverse] at this
        rw [Step.charge];omega

end RCompress.Gzip.Incremental
