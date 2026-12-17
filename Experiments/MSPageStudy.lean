import RCompress.Formats.Brotli.Snapshots.Order.DivisorEvents

namespace Experiments.MSPageStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail.Prune.Ranges

def run : IO Unit := do
  IO.println "positions,units,pairs,pages,oneRead,twoRead,loads,brutePairs"
  for n in [0,1,7,8,9,16,17,31,32,33,63,64,65,129,256,512,1024,2048,4096,8192,16384,32767,32768] do
    let m := Ranges.budget n
    let us := Tail.periods n
    let mut single := 0
    let mut two := 0
    let mut brute := 0
    for u in us do
      let b := (n+8*u-1)/(8*u)
      if u == 2^u.log2 then single := single+b else two := two+b
      if m ≤ 256 then
        for j in [1:m+1] do
          if u*j ≤ m then brute := brute+1
    let hits := Ranges.taps n us
    let d := Ranges.pairs m m
    unless hits == m+d && hits == single+two && (m > 256 || brute == d) do
      throw <| IO.userError "divisors"
    let tiny := if m ≤ 256 then toString brute else "na"
    IO.println s!"{n},{m},{d},{hits},{single},{two},{single+2*two},{tiny}"

end Experiments.MSPageStudy
