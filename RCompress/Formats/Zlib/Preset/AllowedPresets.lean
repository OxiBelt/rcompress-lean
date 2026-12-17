import RCompress.Formats.Zlib.Preset.AnswerReduction

namespace RCompress.Zlib.Preset
open Wire LZ

namespace Catalogue
open Signature

/-- Candidate presets are supplied by the enclosing format.
    A stream with FDICT clear is always eligible to use no preset. -/
def Allowed (ds : List Bytes) (k : Nat) (src out : Bytes) :=
  out.length ≤ k ∧ (Zlib.Stream none out src ∨ ∃ d ∈ ds, Zlib.Stream (some d) out src)

def oracle (ds : List Bytes) (k : Nat) (src : Bytes) :=
  solve (fun d => Zlib.decode d k src) (none :: ds.map some)

variable {ds : List Bytes} {k : Nat} {src out : Bytes}

theorem possible :
    Allowed ds k src out ↔
      Zlib.decode none k src = some out ∨ ∃ d ∈ ds, Zlib.decode (some d) k src = some out := by
  simp only [Allowed,Zlib.decode_iff]
  grind

theorem correct (ds : List Bytes) (k : Nat) (src : Bytes) :
    (oracle ds k src).Exact (Allowed ds k src) := by
  apply Answer.congruent (solution _ _)
  intro y
  rw [possible]
  simp [Possible]
  grind

theorem reorderChoices {es : List Bytes} (same : ∀ d, d ∈ ds ↔ d ∈ es) (k : Nat) (src : Bytes) :
    oracle ds k src = oracle es k src := by
  refine Answer.unique (Answer.congruent (correct ds k src) ?_) (correct es k src)
  intro y
  simp only [Allowed,same]

theorem single (d : Bytes) (k : Nat) (src : Bytes) :
    oracle [d] k src = Answer.absent.add (Zlib.decode (some d) k src) := by
  have transfer (x : Bytes) (yes : Zlib.decode none k src = some x) :
      Zlib.decode (some d) k src = some x := by
    obtain ⟨room,h⟩ := Zlib.decode_iff.mp yes
    apply Zlib.decode_iff.mpr
    refine ⟨room,?_⟩
    have lift {f : Bool} {history ident : Bytes} (seed : Seed none f history ident) :
        Seed (some d) f history ident := by
      cases seed with
      | bare => exact .bare
      | dict invalid _ => contradiction
    cases h with
    | data ok seed raw sum => exact .data ok (lift seed) raw sum
  refine Answer.unique (correct _ _ _) (Answer.congruent (Answer.extend Answer.initial _) ?_)
  intro y
  rw [possible]
  simp only [false_or,List.mem_singleton,exists_eq_left]
  exact ⟨Or.inr,fun h => h.elim (transfer y) id⟩

end Catalogue

end RCompress.Zlib.Preset
