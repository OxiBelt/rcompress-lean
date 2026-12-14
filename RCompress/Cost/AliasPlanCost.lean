import RCompress.Algorithms.AliasPlan

namespace RCompress.Deflate.Variant.Repair
open Wire

def write (ps : List Splice.Piece) := pack (Splice.encode 0 ps)
def lower (rs : List Record) := write (solve 0 rs)

variable {rule : Dynamic.Rule} {rs : List Record} {bs input : Bytes}
  {ps : List Splice.Piece} {w : Nat} {h out : Bytes}

theorem minimum (candidate : From rs ps) :
    (lower rs).length ≤ (write ps).length := by
  have best := best_end (Nat.le_refl 0) candidate
  unfold finish at best
  rw [lower,write,write,pack_length,pack_length];omega

theorem correct (ok : Program rule rs input)
    (expansion : LZ.Expands (Fused.policy w) h (atoms rs) out) :
    Stream rule w h out (lower rs) := by
  obtain ⟨_,_,syntaxOk,_⟩ := ok
  obtain ⟨nonempty,parts⟩ := ready syntaxOk (path rs 0)
  exact Splice.Emits.stream ⟨_,parts,expansion⟩ nonempty

theorem count (i : Nat) (rs : List Record) : (solve i rs).length = rs.length := by
  induction rs generalizing i with
  | nil => rfl
  | cons r rs ih => simp [solve,ih]

end RCompress.Deflate.Variant.Repair
