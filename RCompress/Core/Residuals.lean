import RCompress.Core.ByteScan
import RCompress.Core.Numbering

namespace RCompress.Wire
variable {ι σ α : Type}

/-- The observation includes the parsed result and exact untouched
    suffix. Each chosen prefix requires further input and is completable. -/
structure Witnesses (read : ByteReader α) (pre : ι → Bytes) : Prop where
  partial_ : ∀ i, read (pre i) = none
  extends_ : ∀ i, ∃ xs y, read (pre i ++ xs) = some (y,[])
  separate : ∀ i j, (∀ xs, read (pre i++xs) = read (pre j++xs)) → i = j

namespace Witnesses
variable {read : ByteReader α} {pre : ι → Bytes}

theorem waiting (w : Witnesses read pre) (p : Scanner σ α) (same : p.read = read) (i : ι) :
    ∃ q, p.feed p.start (pre i) = (.need q,[]) := by
  obtain ⟨xs,x,good⟩ := w.extends_ i
  have short := w.partial_ i
  rw [← same,Scanner.read,Scanner.continuation] at good
  rw [← same,Scanner.read,Scanner.fromState] at short
  cases hit : p.feed p.start (pre i) with
  | mk g r =>
    rw [hit] at good short
    cases g with
    | need q => exact ⟨q,by rw [Scanner.exhausted hit]⟩
    | accept => contradiction
    | reject => simp [Scanner.reject_eq] at good

theorem distinct (w : Witnesses read pre) (p : Scanner σ α) (same : p.read = read) :
    ∃ f : ι → σ, ∀ i j, f i = f j → i = j := by
  let f i := (w.waiting p same i).choose
  have h (i : ι) : p.feed p.start (pre i) = (.need (f i),[]) := (w.waiting p same i).choose_spec
  refine ⟨f,?_⟩
  intro i j eq
  apply w.separate
  intro tail
  rw [← same,Scanner.read,Scanner.continuation,Scanner.continuation,h i,h j,eq]

theorem minimum (w : Witnesses read pre) (count : Numbering ι) (p : Scanner σ α)
    (same : p.read = read) (capacity : Nat) (code : σ → Nat)
    (injective : ∀ a b, code a = code b → a = b) (small : ∀ a, code a < capacity) :
    count.count ≤ capacity := by
  obtain ⟨f,distinct⟩ := w.distinct p same
  exact count.minimum (fun i => code (f i)) (fun i j eq => distinct i j (injective _ _ eq))
    capacity (fun i => small _)

end Witnesses
end RCompress.Wire
