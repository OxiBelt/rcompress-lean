import RCompress.Formats.Zstd.Templates.Schedule.RenderPath
import RCompress.Formats.Zstd.Templates.StreamDecode

namespace RCompress.Zstd.Templates.Schedule
open Huffman

def log (chunks : List Bytes) : List Mark := ((loop (jobs chunks)).view.best none).marks
def predicted (chunks : List Bytes) := price (loop (jobs chunks)).view none (jobs chunks)
def frame (chunks : List Bytes) :=
  wrap (render none (log chunks) chunks.length chunks)

theorem minimum (chunks : List Bytes) :
    Optimum none (jobs chunks) (log chunks) (predicted chunks) := by
  rw [log,predicted,(correct (jobs chunks)).2.2]
  exact solvePrice _ _

theorem forecast {chunks : List Bytes} (fits : Fits chunks) :
    (frame chunks).length = 6+predicted chunks := by
  obtain ⟨_,_,h⟩ := realizes (minimum chunks).1 fits .rfc []
  rw [frame,wrap,List.length_append,h]
  exact congrArg (·+predicted chunks) (by decide +kernel)

theorem grammar {chunks : List Bytes} (fits : Fits chunks) (live : chunks ≠ [])
    (rule : WindowRule) :
    Stream (Group.profile rule) (frame chunks) chunks.flatten := by
  obtain ⟨_,run,_⟩ := realizes (minimum chunks).1 fits rule []
  exact frame_valid (shape live fits none (log chunks) chunks.length) run

theorem roundtrip_iff {chunks : List Bytes} (fits : Fits chunks) (live : chunks ≠ [])
    (rule : WindowRule) (k : Nat) :
    readSeriesFast (Group.profile rule) k (frame chunks) = some chunks.flatten ↔
      chunks.flatten.length ≤ k := by
  rw [Templates.exact]
  exact and_iff_right (grammar fits live rule)

theorem roundtrip {chunks : List Bytes} (fits : Fits chunks) (live : chunks ≠ [])
    (rule : WindowRule) (k : Nat) :
    readSeriesFast (Group.profile rule) k (frame chunks) =
      if chunks.flatten.length ≤ k then some chunks.flatten else none := by
  split
  next yes => exact (roundtrip_iff fits live rule k).mpr yes
  next no =>
    cases result : readSeriesFast (Group.profile rule) k (frame chunks) with
    | none => rfl
    | some out =>
      have shape := (Templates.exact ..).mp result
      have left := (roundtrip_iff fits live rule (k+chunks.flatten.length)).mpr (by omega)
      have right := (Templates.exact ..).mpr
        (And.intro shape.1 (show out.length ≤ k+chunks.flatten.length from by omega))
      have eq := Option.some.inj (right.symm.trans left)
      subst out
      exact (no shape.2).elim

theorem bound {chunks : List Bytes} (fits : Fits chunks) :
    (frame chunks).length ≤ 6 + chunks.flatten.length + 3*chunks.length := by
  have := (minimum chunks).2 _ _ (plain none (jobs chunks))
  have := ceiling chunks
  rw [forecast fits]
  omega

end RCompress.Zstd.Templates.Schedule
