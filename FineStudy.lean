import RCompress.Formats.Brotli.Staged.MixRead
import RCompress.Experiments.TallWire

open RCompress Wire Brotli Staged

namespace FineStudy
open Limit.Peak Choices

def choice (i : Nat) : Choices :=
  ⟨i.testBit 0,i.testBit 1,i.testBit 2,i.testBit 3,i.testBit 4,i.testBit 5,i.testBit 6⟩

def oracle (large : Bool) : IO Unit := do
  let distance := if large then 5352 else 2672
  let options := (List.range 128).map fun i =>
    let demands := [1614,512,1432,31,1352,3592,distance]
    let bulk := [3,1,2,17408,256,256,256]
    let fine := [975,256,582,34816,70400,185088,293632]
    let requirement := (List.range 7).foldl
      (fun w j => if i.testBit j then max w demands[j]! else w) 24
    let charge := (List.range 7).foldl (fun sum j =>
      sum + (if i.testBit j then bulk[j]! else fine[j]!)) 8
    (requirement,charge,choice i)
  let mut log := 0
  for cap in [:5353] do
    let mut best := 1000000
    for (required,price,q) in options do
      unless decide (q.Fits large cap) == (decide (required ≤ cap)) && q.bill.total == price do
        throw <| IO.userError s!"requirements {large} {repr q} {q.bill.total} {price} {cap}"
      if required ≤ cap then best := min best price
    if cap < 24 then
      unless best == 1000000 do throw <| IO.userError "too short"
    else
      let pick := select large cap
      unless best == pick.bill.total && decide (pick.Fits large cap) do throw <| IO.userError "optimum"
      if best != log then
        IO.println s!"{large},{cap},{best}"
        log := best

def quick : IO Unit := do
  let mut count := 0
  for flag in [false,true] do
    for len in [:11] do
      for word in [:2^len] do
        let bits := low len word
        let ref := ((coding flag).run bits).map Prod.snd
        for w in [24,31,512,1432,1614,5352] do
          let got := Choices.read flag w (bits.map fun b => [b])
          unless got.result.map Prod.snd == ref && got.stats.peak < w do
            throw <| IO.userError "prefix"
          count := count+1
  let mut complete := 0
  for p in List.finRange 4 do
    for i in List.finRange 16 do
      let m := Encode.Config.mk p i
      let bits := Encode.preludeBits m (library m)
      for cap in [24,5352] do
        let t := Choices.read false cap ((bits.map fun b => [b]) ++ [[true]])
        unless t.result.map Prod.snd == some [true] && t.stats.peak < cap do
          throw <| IO.userError "tail"
        complete := complete+1
  IO.println s!"{count} bitwise prefixes, {complete} bitwise complete controls"

def packets (xs : Bits) (q : Nat) : List Bits := Id.run do
  let mut data := xs
  let mut answer := []
  while !data.isEmpty do
    answer := data.take q :: answer
    data := data.drop q
  return answer.reverse

structure Row where
  cap : Nat
  budget : Nat
  stats : Script.Stats

def cheaper (a b : Row) :=
  a.stats.peak ≤ b.stats.peak && a.stats.saved ≤ b.stats.saved && a.stats.successes ≤ b.stats.successes &&
    (a.stats.peak < b.stats.peak || a.stats.saved < b.stats.saved || a.stats.successes < b.stats.successes)

def run (flag : Bool) (block : Nat) : IO Unit := do
  let bits := headerBits (widest flag)
  let cut := catBits.length-1
  let probe := Choices.read flag 24 [bits.take cut,bits.drop cut]
  unless probe.stats.peak == 23 && probe.result.map Prod.snd == some [] do
    throw <| IO.userError "missing last bit"
  let parts := packets bits block
  let mut rows : List Row := []
  let caps := [24,31,512,1352,1432,1614] ++ if flag then [3592,5352] else [2672,3592]
  for cap in caps do
    let q := select flag cap
    let result := Choices.read flag cap parts
    let a := result.stats
    unless result.result.map Prod.snd == some [] && a.peak < cap && a.successes ≤ q.bill.total &&
        a.misses+1 == parts.length do throw <| IO.userError "run"
    rows := ⟨cap,q.bill.total,a⟩::rows
  for r in rows.reverse do
    let a := r.stats
    let best := !rows.any (fun x => cheaper x r)
    IO.println s!"{flag},{block},{r.cap},{r.budget},{a.successes},{a.misses},{a.peak},{a.saved},{best}"
  (← IO.getStdout).flush

end FineStudy

def main (args : List String) : IO Unit := do
  match args with
  | ["--oracle"] =>
    IO.println "extended,readBits,callBound"
    for flag in [false,true] do FineStudy.oracle flag
  | ["--quick"] => FineStudy.quick
  | ["--profiles"] =>
    IO.println "extended,packetBits,readBits,callBound,hits,misses,peakSaved,sumSaved,frontier"
    for flag in [false,true] do
      for chunk in [1024,32768] do FineStudy.run flag chunk
  | _ => throw <| IO.userError "FineStudy --oracle | --quick | --profiles"
