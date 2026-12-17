import RCompress.Formats.Zlib.Preset.ConsensusHit

namespace RCompress.Zlib.Preset
open Wire LZ

namespace Catalogue
open Signature

/-- Exact fallback is retained even for classes that fail the envelope test. -/
def dispatch (m : Header) (k : Nat) (body : Bytes) : Option Bucket → Answer
  | none => .absent
  | some b =>
    if (request m k body).demand ≤ b.code then
      Answer.absent.add (cached m.window k body b.representative)
    else evaluate m k body b.members

variable {m : Header} {k i : Nat} {body : Bytes} {ds : List Bytes} {db : Index}

theorem exactDispatch (valid : m.Valid) (on : m.preset)
    (same : ∀ d ∈ ds, Adler.digest d = i) :
    dispatch m k body (prepared (frozen ds)) = evaluate m k body (frozen ds) := by
  cases ds with
  | nil => rfl
  | cons d ds =>
    change dispatch m k body (some (join (freeze d) (frozen ds))) = _
    rw [dispatch]
    split
    next yes => exact (solo valid on same yes).symm
    next => rfl

theorem decision (index : ValidIndex ds db) (valid : m.Valid) (on : m.preset)
    (fits : i < 2^32) (k : Nat) (body : Bytes) :
    dispatch m k body (db i) = oracle ds k (word m i body) := by
  have same (d : Bytes) (hit : d ∈ bucket ds i) := (membership.mp hit).2
  rw [index i,exactDispatch valid on same,←compatible ds i]
  exact exhaustive (compatible ds) valid on fits k body

theorem absent (index : ValidIndex ds db) :
    db i = none ↔ ∀ d ∈ ds, Adler.digest d ≠ i := by
  rw [index i,←missing (compatible ds),compatible ds i]
  cases frozen (bucket ds i) <;> simp [prepared]

end Catalogue

end RCompress.Zlib.Preset
