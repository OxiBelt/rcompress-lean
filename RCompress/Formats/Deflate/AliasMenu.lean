import RCompress.Formats.Deflate.AliasReady
import RCompress.Formats.Deflate.SpliceMany

namespace RCompress.Deflate.Variant.Repair
open Wire LZ

def fixedFor (r : Record) := Splice.Piece.fixed (body fixedLL fixedD r.atoms)

def offer : Record → Option Splice.Piece
  | .stored xs => some (.stored [] xs)
  | .fixed _ => none
  | .coded b header ts =>
    if 0 < ordinary b ∨ count258 ts = 0 then some (.dynamic (header++body b.ll b.dd ts))
    else none

def options (r : Record) := fixedFor r::(offer r).toList

variable {rule : Dynamic.Rule} {pos : Nat} {last : Bool} {r : Record} {bs : Bits}
  {p : Splice.Piece}

theorem base (good : Section rule pos last r bs) : Splice.Spells rule (fixedFor r) r.atoms := by
  refine .fixed (body_encoding.mpr ⟨?_,rfl⟩)
  cases good with
  | stored => exact fixed_ready (literals limits [] _)
  | fixed code | coded _ code => exact fallback code

theorem unchanged (good : Section rule pos last r bs) (found : offer r = some p) :
    Splice.Spells rule p r.atoms := by
  cases good with
  | stored word =>
    cases found
    cases word with
    | block _ _ _ size => exact .stored _ _ (by omega)
  | fixed => contradiction
  | coded head code =>
    rw [offer] at found
    split at found
    next allow =>
      cases found
      exact .dynamic head (body_encoding.mpr ⟨(possible code).mpr allow,rfl⟩)
    next => contradiction

theorem offers (good : Section rule pos last r bs) (choice : p ∈ options r) :
    Splice.Spells rule p r.atoms := by
  rcases List.mem_cons.mp choice with rfl|other
  · exact base good
  · exact unchanged good (Option.mem_toList.mp other)

inductive From : List Record → List Splice.Piece → Prop where
  | nil : From [] []
  | step {r p rs ps} : p ∈ options r → From rs ps → From (r::rs) (p::ps)

theorem ready {rs : List Record} {ps : List Splice.Piece}
    (ok : Script rule pos rs bs) (taken : From rs ps) :
    ps ≠ [] ∧ Splice.Parts rule ps (atoms rs) := by
  induction ok generalizing ps with
  | last head =>
    cases taken with
    | step choice tail =>
      cases tail
      exact ⟨by simp,by simpa [one] using Splice.Parts.cons (offers head choice) Splice.Parts.nil⟩
  | more head _ ih =>
    cases taken with
    | step choice tail =>
      exact ⟨by simp,Splice.Parts.cons (offers head choice) (ih tail).2⟩

end RCompress.Deflate.Variant.Repair
