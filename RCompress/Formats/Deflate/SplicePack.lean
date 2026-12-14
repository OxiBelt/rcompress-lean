import RCompress.Formats.Deflate.SpliceWrite
import RCompress.Pipeline.CarryPrice

namespace RCompress.Deflate.Splice
open Wire

def fuse (s : Carry) (pos : Nat) : List Piece → Carry
  | [] => s
  | a::ps => fuse (s.push (a.bits pos ps.isEmpty)) (pos+a.span pos) ps

theorem fused {s : Carry} (valid : s.Valid) (pos : Nat) (ps : List Piece) :
    (fuse s pos ps).Valid ∧ (fuse s pos ps).bits = s.bits ++ encode pos ps := by
  induction ps generalizing s pos with
  | nil => exact ⟨valid,(List.append_nil _).symm⟩
  | cons a ps ih =>
    obtain ⟨safe,put⟩ := Carry.pushed valid (a.bits pos ps.isEmpty)
    obtain ⟨fit,eq⟩ := ih safe (pos+a.span pos)
    rw [fuse]
    exact ⟨fit,by rw [eq,put,encode,Piece.size,List.append_assoc]⟩

def run (ps : List Piece) := (fuse {} 0 ps).finish
def output (ps : List Piece) := (run ps).1

theorem run_eq (ps : List Piece) :
    run ps = (pack (encode 0 ps),Writer.loads 0 (encode 0 ps).length) := by
  obtain ⟨fit,eq⟩ := fused Carry.first 0 ps
  rw [run,Carry.finished fit,eq];rfl

theorem written (ps : List Piece) : output ps = pack (encode 0 ps) := by
  rw [output,run_eq]

theorem identical (ps : List Piece) : output ps = publish ps := by
  rw [written,wire]

end RCompress.Deflate.Splice
