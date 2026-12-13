import RCompress.Pipeline.Processor
import RCompress.Cost.PortBounds

namespace RCompress.Envelope
open Deflate

structure Seal (τ : Type) where
  init : τ
  update : τ → Bytes → τ
  trailer : τ → Bytes
  append : ∀ s xs ys, update s (xs++ys) = update (update s xs) ys
  size : ∀ s, (trailer s).length ≤ 8

inductive Body (τ : Type) where
  | active (c : Streaming.Config) (u : Streaming.Port) (stamp : τ)
  | trailer (left : Nat) (expect : Bytes)

namespace Body
variable {τ : Type}

def valid : Body τ → Prop
  | .active c s _ => ∃ h, Streaming.Ready c s h
  | .trailer _ expect => expect.length ≤ 8

/-- Compare the trailer as bytes arrive, retaining only the unmatched
    part of the expected trailer. -/
def check (left : Nat) : Bytes → Bytes → Result (Body τ)
  | [],xs => .done [] left xs
  | expected@(_::_),[] => .more [] (.trailer left expected)
  | a::as,b::bs => if a = b then check left as bs else .error .trailer

variable {left : Nat} {expected xs out tail : Bytes} {t : Body τ}

theorem check_keep (small : expected.length ≤ 8)
    (hit : check left expected xs = .more out t) : t.valid := by
  induction expected generalizing xs with
  | nil => contradiction
  | cons b bs ih =>
    cases xs with
    | nil => cases hit;exact small
    | cons x xs =>
      rw [check] at hit
      split at hit
      · exact ih (by simp at small;omega) hit
      · contradiction

theorem check_more (k : Nat) (f : Body τ → Bytes → Result (Body τ))
    (rule : ∀ n target data, f (.trailer n target) data = check n target data)
    (expected xs ys : Bytes) :
    check k expected (xs++ys) = (check k expected xs).after f ys := by
  induction expected generalizing xs with
  | nil => rfl
  | cons a as ih =>
    cases xs with
    | nil => simp [Result.after,check,rule,Result.add_nil]
    | cons b bs =>
      by_cases same : a = b
      · subst b;simpa [check] using ih bs
      · simp [check,same,Result.after]

theorem check_iff {k n : Nat} :
    (check (τ := τ) k expected xs).extract = some (out,n,tail) ↔
      out = [] ∧ n = k ∧ xs = expected++tail := by
  induction expected generalizing xs with
  | nil => simp [check,Result.extract,eq_comm]
  | cons a as ih =>
    cases xs with
    | nil => simp [check,Result.extract]
    | cons b bs =>
      rw [check];split <;> simp_all [Result.extract,eq_comm,and_left_comm]

theorem added (x : Result (Body τ)) (bs : Bytes) :
    (x.add bs).extract = x.extract.map (fun (v,k,tail) => (bs++v,k,tail)) := by
  cases x <;> rfl

theorem checked {k n : Nat} (before : Bytes) :
    ((check (τ := τ) k expected xs).add before).extract = some (out,n,tail) ↔
      out = before ∧ n = k ∧ xs = expected++tail := by
  rw [added,Option.map_eq_some_iff]
  constructor
  · rintro ⟨⟨a,y,r⟩,hit,eq⟩
    obtain ⟨rfl,rfl,rfl⟩ := check_iff.mp hit
    cases eq
    simp
  · rintro ⟨rfl,rfl,rfl⟩
    exact ⟨([],n,tail),check_iff.mpr ⟨rfl,rfl,rfl⟩,by simp⟩

end Body
end RCompress.Envelope
