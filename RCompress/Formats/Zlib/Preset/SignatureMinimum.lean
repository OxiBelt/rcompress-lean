import RCompress.Formats.Zlib.Preset.AllSignatures

import RCompress.Core.Numbering

namespace RCompress.Zlib.Preset
open Wire LZ

namespace Signature

/-- Fixed state retained for all later header and resource questions.
    The readout has no access to the original dictionaries. -/
def Solves (capacity : Nat) (save : Bytes → Bytes → Nat) (read : Nat → Query → Bool) :=
  ∀ d e, save d e < capacity ∧ ∀ q : Query, q.Valid → (read (save d e) q ↔ q.Agrees d e)

def lookupCode (code : Nat) (q : Query) := matchesQuery code q.head q.raw q.credit

theorem achieved : Solves 11 tag lookupCode :=
  fun d e => ⟨size d e,fun _ ok => exact ok.1 ok.2 _ _⟩

variable {capacity : Nat} {save : Bytes → Bytes → Nat} {read : Nat → Query → Bool}

theorem distinguishes (solves : Solves capacity save read) {d e x y : Bytes}
    (same : save d e = save x y) : SameAnswers d e x y := by
  intro q ok
  rw [←(solves d e).2 q ok,same,(solves x y).2 q ok]

theorem minimum (ok : Solves capacity save read) : 11 ≤ capacity := by
  let f := fun i : Fin 11 => save (examplePair i).1 (examplePair i).2
  have injective (i j : Fin 11) (eq : f i = f j) : i = j :=
    (distinguishing i j).mp (distinguishes ok eq)
  exact (Numbering.numbers 11 (by decide)).minimum f injective capacity (fun _ => (ok _ _).1)

theorem feasible (k : Nat) : (∃ f r, Solves k f r) ↔ 11 ≤ k := by
  constructor
  · rintro ⟨_,_,ok⟩;exact minimum ok
  · intro possible
    exact ⟨tag,lookupCode,fun d e => ⟨Nat.lt_of_lt_of_le (size d e) possible,(achieved d e).2⟩⟩

theorem bits (n : Nat) : (∃ f r, Solves (2^n) f r) ↔ 4 ≤ n := by
  rw [feasible]
  constructor
  · intro h
    apply Nat.le_of_not_gt
    intro short
    have low := Nat.pow_le_pow_right (by decide : 0 < 2) (show n ≤ 3 by omega)
    omega
  · exact fun h => Nat.le_trans (by decide : 11 ≤ 2^4) (Nat.pow_le_pow_right (by decide) h)

end Signature

end RCompress.Zlib.Preset
