import RCompress.Algorithms.Reservation.FrameScheduled

namespace RCompress.LZ.Reservation
namespace Scheduled
open Buffer

namespace Frames
open RCompress.Zstd RCompress.Zstd.SplitReplay

def standard (s : Strategy) (p : Policy) (k : Nat) (h : Header)
    (bs : List Block) (cs : Option Nat) : Option Bytes := do
  if h.window ≤ p.maxWindow then
    let d ← chooseDictionary p h.dictionary
    let (out,_) ← payload s (source p h d) d.tracks k bs
    if lengthOK h.content out.length ∧ Zstd.check out h.checksum cs then some out else none
  else none

def frame (s : Strategy) (p : Policy) (k : Nat) : Frame → Option Bytes
  | .skip .. => some []
  | .standard h bs cs =>
    if admitted h k then standard s p (allowance h.content k) h bs cs else none

theorem standardEq (s : Strategy) (p : Policy) (k : Nat) (h : Header)
    (bs : List Block) (cs : Option Nat) :
    standard s p k h bs cs = decodeFrame p k (.standard h bs cs) := by
  simp only [standard,decodeFrame,payloadEq,context_eq,bounded_blocks_eq]

theorem frameEq (s : Strategy) (p : Policy) : frame s p = decodeFrame p := by
  funext k f
  cases f with
  | skip => rfl
  | standard h bs cs =>
    rw [frame]
    split
    next => rw [standardEq,restrict]
    next no => exact (impossible p no bs cs).symm

theorem frameIff (s : Strategy) (p : Policy) (k : Nat) (f : Frame) (xs : Bytes) :
    frame s p k f = some xs ↔ FrameOutput p f xs ∧ xs.length ≤ k := by
  rw [frameEq,frame_exact]

end Frames

end Scheduled
end RCompress.LZ.Reservation
