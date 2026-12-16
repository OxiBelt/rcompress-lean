import RCompress.Formats.Deflate.Coupled.NibbleInversion

namespace RCompress.Deflate.Coupled.Nibble
open RCompress.Deflate.Dynamic LZ Wire PrefixCode

theorem replace (a : Window) (w : Nat) (history : Bytes) (k : Nat) (bs : Bytes) :
    scan a k bs = readStream .complete w history k (lead a ++ bs) := by
  apply Option.ext
  intro (xs,rest)
  rw [scanned,recognized]

/-- Probe only the beginning of a final dynamic block. A confirmed
    header commits the decoder to the pair loop even on failure. -/
def read (mode : Probe.Mode) (w : Nat) (history : Bytes) (k : Nat) (bs : Bytes) :=
  match Probe.gate mode bs with
  | none => readStream .complete w history k bs
  | some (a,body) => scan a k body

theorem read_exact (mode : Probe.Mode) (w : Nat) (history : Bytes) (k : Nat) (bs : Bytes) :
    read mode w history k bs = readStream .complete w history k bs := by
  rw [read]
  split
  · rfl
  next a body hit =>
    rw [Probe.gate_iff.mp hit,replace a w history]

def strict (mode : Probe.Mode) (k : Nat) (bs : Bytes) : Option Bytes := do
  let (out,rest) ← read mode 32768 [] k bs
  if rest = [] then some out else none

theorem strict_exact (mode : Probe.Mode) (k : Nat) (bs : Bytes) :
    strict mode k bs = inflate k bs := by
  rw [strict,read_exact]
  rfl

theorem hit_cost {mode : Probe.Mode} {bs payload : Bytes} {a : Window} (k : Nat)
    (hit : Probe.gate mode bs = some (a,payload)) :
    (lead a).length + inspected k payload ≤ min bs.length (13+k/2+1) := by
  have := work k payload
  have := (span a).2.1
  rw [Probe.gate_iff.mp hit,List.length_append,length]
  omega

end RCompress.Deflate.Coupled.Nibble
