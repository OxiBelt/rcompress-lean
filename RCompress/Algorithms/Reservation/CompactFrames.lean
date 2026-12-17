import RCompress.Algorithms.Reservation.CompactBlock
import RCompress.Algorithms.Reservation.ScheduledFile

namespace RCompress.LZ.Reservation.Compact
open RCompress.Zstd RCompress.Zstd.SplitReplay Scheduled.Frames
namespace Zstd
open Scheduled

def run (src : Sources) (t : Tracks) (a : Buffer.History) (written left : Nat) :
    List Block → Option (Bytes × Tracks)
  | [] => some ([],t)
  | b::rest => do
    let (data,t') ← buffered src t a.ring written left b
    if rest.isEmpty then return (data.toList,t')
    let (out,last) ← run src t' (Compact.push a data) (written+data.size) (left-data.size) rest
    return (data.toList++out,last)

theorem runEq (src : Sources) (t : Tracks) (a : Buffer.History) (written left : Nat)
    (bs : List Block) :
    Compact.Zstd.run src t a written left bs = Frames.run src t a written left bs := by
  induction bs generalizing t a written left with
  | nil => rfl
  | cons b bs ih => simp only [Compact.Zstd.run,Frames.run,pushEq,ih]

def standard (s : Strategy) (p : Policy) (k : Nat) (h : Header) (bs : List Block)
    (cs : Option Nat) : Option Bytes := do
  if h.window ≤ p.maxWindow then
    let d ← chooseDictionary p h.dictionary
    let src := source p h d
    let a := Buffer.create (s.plan (Frames.ceiling src k))
    let (out,_) ← Compact.Zstd.run src d.tracks a 0 k bs
    if lengthOK h.content out.length ∧ RCompress.Zstd.check out h.checksum cs then
      some out else none
  else none

def frame (s : Strategy) (p : Policy) (k : Nat) : Frame → Option Bytes
  | .skip .. => some []
  | .standard h bs cs =>
    if admitted h k then Compact.Zstd.standard s p (allowance h.content k) h bs cs else none

theorem frameEq (s : Strategy) (p : Policy) :
    Compact.Zstd.frame s p = Frames.frame s p := by
  funext credit f
  cases f with
  | skip => rfl
  | standard =>
    simp only [Compact.Zstd.frame,Frames.frame,Compact.Zstd.standard,Frames.standard,
      Compact.Zstd.runEq,Frames.payload]

def decode (s : Strategy) (p : Policy) (k : Nat) (xs : Bytes) : Option Bytes := do
  if xs = [] then none else
    let frames ← RCompress.Zstd.readSeries (xs.length/8) xs
    concatenate (Compact.Zstd.frame s p) k frames

theorem decodeEq (s : Strategy) (p : Policy) :
    Compact.Zstd.decode s p = RCompress.Zstd.decode p := by
  funext k xs
  rw [Compact.Zstd.decode,Compact.Zstd.frameEq,← Frames.decodeEq s p,Frames.decode]

end Zstd

end RCompress.LZ.Reservation.Compact
