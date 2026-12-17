import RCompress.Algorithms.Reservation.ReachScheduled

namespace RCompress.LZ.Reservation
namespace Scheduled
open Buffer

namespace Frames
open RCompress.Zstd RCompress.Zstd.SplitReplay

variable {src : Sources} {credit : Nat} {a : History} {h : Bytes} {plan : List Nat}

theorem blockEq (valid : Holds a (ceiling src credit) plan h) (used : h.length ≤ credit)
    (old : Tracks) (k : Nat) (b : Block) :
    buffered src old a.ring h.length k b =
      (part src.ctx old h k b).map (fun z => (z.1.toArray,z.2)) := by
  obtain ⟨tape,space⟩ := Frames.enough valid used
  unfold Buffer.stage at tape space
  rw [buffered,part]
  simp only [indexed_eq,show src.ctx.window = src.window from rfl,
    Zstd.SplitReplay.loop_eq _ _ _ tape space]
  split
  · cases lit : Literals.read old.tree (min k (blockLimit src.window)) b.payload with
    | none => rfl
    | some value =>
      obtain ⟨pool,tree,rest⟩ := value
      simp only [Option.bind_eq_bind,Option.bind_some]
      cases seq : Seq.readSection old.tables rest with
      | none => rfl
      | some value =>
        obtain ⟨qs,tables⟩ := value
        simp only [Option.bind_some]
        cases done : execute src.ctx old.repeats h pool (min k (blockLimit src.window)) qs <;>
          simp [Tape.append]
  · cases plainBlock (min k (blockLimit src.window)) b <;> rfl

end Frames

end Scheduled
end RCompress.LZ.Reservation
