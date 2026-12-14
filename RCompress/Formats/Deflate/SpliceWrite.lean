import RCompress.Formats.Deflate.SpliceMany
import RCompress.Cost.DrainOptimal

namespace RCompress.Deflate.Splice
open Wire

def drive : List Piece → Nat → Writer → Nat → Writer × Nat
  | [],_,s,c => (s,c)
  | a::ps,pos,s,c =>
    let (next,count) := Writer.bulk s (a.bits pos ps.isEmpty) c
    drive ps (pos+a.span pos) next count

def calls (pos : Nat) : List Piece → Nat
  | [] => 0
  | a::ps => Writer.loads (pos%8) (a.span pos)+calls (pos+a.span pos) ps

theorem driven {s : Writer} (ok : Writer.Limited 64 s) {pos : Nat}
    (phase : pos%8 = s.phase) (ps : List Piece) (n : Nat) :
    Writer.Limited 64 (drive ps pos s n).1 ∧
    (drive ps pos s n).1.bits = s.bits ++ encode pos ps ∧
    (drive ps pos s n).2 = n + calls pos ps := by
  induction ps generalizing pos s n with
  | nil => simp [drive,encode,calls,ok]
  | cons a ps ih =>
    obtain ⟨safe,e,count⟩ := Writer.bulk_ok ok (a.bits pos ps.isEmpty) n
    have align : (pos+a.span pos)%8 = (Writer.bulk s (a.bits pos ps.isEmpty) n).1.phase := by
      rw [← Writer.invariant,e,List.length_append,Piece.size]
      rw [← Writer.invariant] at phase
      omega
    obtain ⟨good,same,meter⟩ := ih safe align (Writer.bulk s (a.bits pos ps.isEmpty) n).2
    rw [drive]
    refine ⟨good,?_,?_⟩
    · rw [same,e,encode,Piece.size,List.append_assoc]
    · rw [meter,count,calls,Piece.size,phase,Nat.add_assoc]

def publish (ps : List Piece) := (drive ps 0 {} 0).1.finish

theorem wire (ps : List Piece) : publish ps = pack (encode 0 ps) := by
  obtain ⟨ok,same,_⟩ := driven (pos := 0) (s := {}) ⟨Writer.initial,by decide⟩ rfl ps 0
  rw [publish,Writer.finish_eq ok.1,same];rfl

theorem total (ps : List Piece) : (drive ps 0 {} 0).2 = calls 0 ps := by
  have eq := driven (pos := 0) (s := {}) ⟨Writer.initial,by decide⟩ rfl ps 0
  rw [eq.2.2,Nat.zero_add]

end RCompress.Deflate.Splice
