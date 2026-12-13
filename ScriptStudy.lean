import RCompress.Cost.StageSavings
import RCompress.Experiments.TallWire

open RCompress Wire Brotli Wire.Script

namespace ScriptStudy
open Limit.Peak

def pieces (w : Nat) (xs : Bits) : List Bits := Id.run do
  let mut parts := []
  let mut bits := xs
  while !bits.isEmpty do
    parts := bits.take w :: parts
    bits := bits.drop w
  return parts.reverse

def partitions (mask : Nat) (xs : Bits) : List Bits :=
  match xs with
  | [] => []
  | x::rest =>
    match partitions (mask/2) rest with
    | [] => [[x]]
    | y::ys => if mask%2 = 0 then (x::y)::ys else [x]::y::ys

def outcome (large : Bool) (bits : Bits) (cuts : List Bits) : IO Stats := do
  let t := Staged.read large cuts
  let result := (coding large).run bits
  unless t.result.map Prod.snd == result.map Prod.snd && cuts.flatten == bits &&
      t.stats.successes ≤ Staged.reads && t.stats.misses ≤ max 1 cuts.length &&
      t.stats.peak < Staged.width large do
    throw <| IO.userError "result, suffix or accounting"
  return t.stats

def oracle : IO Unit := do
  let mut cases := 0
  for n in [:11] do
    for word in [:2^n] do
      let bits := low n word
      for shape in [:2^(n-1)] do
        let cuts := partitions shape bits
        for flag in [false,true] do
          let _ ← outcome flag bits cuts
          cases := cases+1
  let mut singles := 0
  let mut broken := 0
  for p in List.finRange 4 do
    for i in List.finRange 16 do
      let m := Encode.Config.mk p i
      let header := Encode.preludeBits m (library m)
      let tail := [true,true,false]
      let wire := header ++ tail
      unless ((coding false).run wire).map Prod.snd == some tail do throw <| IO.userError "control"
      for cut in [0,1,13,14,header.length/2,header.length-1,header.length,wire.length] do
        let _ ← outcome false wire [wire.take cut,[],wire.drop cut]
        singles := singles+1
      let truncated := header.dropLast
      let _ ← outcome false truncated (pieces 257 truncated)
      for j in [3,9,11,13,14,header.length/2,header.length-1] do
        let mutant := wire.modify j Bool.not
        let _ ← outcome false mutant (pieces 137 mutant)
        if ((coding false).run mutant).isNone then broken := broken+1
  IO.println s!"{cases} short partitions, {singles} split headers, 64 truncations, {broken} of 448 mutations rejected"

structure Sample where
  name : String
  bits : Nat
  refill : Nat
  packets : Nat
  tries : Nat
  peak : Nat
  saved : Nat
  total : Nat
  peakInput : Nat

def beats (a b : Sample) :=
  a.tries ≤ b.tries && a.total ≤ b.total && a.peakInput ≤ b.peakInput &&
    (a.tries < b.tries || a.total < b.total || a.peakInput < b.peakInput)

def Sample.row (p : Sample) (flag : Bool) (best : Bool) :=
  s!"{flag},{p.name},{p.bits},{p.refill},{p.packets},{p.tries},{p.peak},{p.saved},{p.total},{p.peakInput},{best}"

def compare (flag : Bool) (xs : Bits) (w : Nat) : IO (List Sample) := do
  let parts := pieces w xs
  let r := parts.length
  let t := Staged.read flag parts
  let a := t.stats
  let len := xs.length
  let old := w*(r-1)*r/2
  let pk := (r-1)*w
  unless t.result.map Prod.snd == some [] && a.successes == Staged.reads && a.misses+1 == r &&
      a.peak < Staged.width flag && a.saved ≤ old && (pk < Staged.width flag || a.saved < old) do
    throw <| IO.userError s!"counter {flag} {w} {repr a}"
  let plain : Sample := ⟨"whole",len,w,r,r,pk,old,len+old,len⟩
  let staged : Sample := ⟨"trees",len,w,r,a.successes+a.misses,a.peak,a.saved,len+a.saved,min len (w+a.peak)⟩
  return [plain,staged]

def profiles (flag : Bool) (refills : List Nat) : IO Unit := do
  let trial := widest flag
  let header := headerBits trial
  let len := header.length
  let atBit := if flag then len-1 else len-256*Limit.allowance trial.used-1
  let corner := Staged.read flag [header.take atBit,header.drop atBit]
  unless corner.result.map Prod.snd == some [] && corner.stats.peak+1 == Staged.width flag do
    throw <| IO.userError "peak"
  let mut rows : List Sample := []
  for w in refills do rows := rows ++ (← compare flag header w)
  for a in rows do
    IO.println (a.row flag (!rows.any (fun b => beats b a)))
  (← IO.getStdout).flush

end ScriptStudy

def main (args : List String) : IO Unit := do
  match args with
  | ["--oracle"] => ScriptStudy.oracle
  | ["--profiles"] =>
    IO.println "extended,reader,headerBits,packetBits,packets,attempts,peakSaved,sumSaved,joinedBits,joinedPeakBound,frontier"
    for flag in [false,true] do
      ScriptStudy.profiles flag [256,1024,4096,8192,32768,131072,524288,4194304]
  | _ => throw <| IO.userError "ScriptStudy --oracle | --profiles"
