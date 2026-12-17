import RCompress.Algorithms.Reservation.ScheduledFile

namespace Experiments.NZFileStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Buffer
open RCompress.LZ.Reservation.Scheduled
open RCompress.Zstd RCompress.Zstd.SplitReplay RCompress.LZ.Reservation.Scheduled.Frames

def run : IO Unit := do
  IO.println "tag,length,series,bytes,requests,success,refusals,skips"
  let first : Bytes := [1,2,3,4,5,6,7,8]
  let last : Bytes := List.replicate 31 6
  let a := Zstd.encodePlain first
  let b := Zstd.encodePlain last
  for tag in [0:16] do
    let data := (List.range (tag+1)).map fun i => UInt8.ofNat (17*i+7)
    let skip : Bytes := [UInt8.ofNat (80+tag),42,77,24]++Wire.little 4 data.length++data
    let test := [([],none), (skip,some []),(skip++skip,some []),
        (a++skip++b,some (first++last)),(a++b++skip,some (first++last)),
        (skip++a++skip,some first),(a++skip.dropLast,none),
        (a++skip++b.dropLast,none),(skip++[0],none)]
    let mut n := 0
    let mut ok := 0
    let mut sizes := 0
    let mut only := 0
    for (wire,expected) in test do
      sizes := sizes+wire.length
      for k in [0,1,7,8,31,38,39,40] do
        let ref := Zstd.decode Zstd.http k wire
        let exact := expected.bind (fun xs => if xs.length ≤ k then some xs else none)
        unless ref == exact do throw <| IO.userError "fixture"
        for s in [Strategy.terminal,.minimax,.powers] do
          let out := Frames.decode s Zstd.http k wire
          unless out == ref do throw <| IO.userError "agreement"
          if out.isSome then ok := ok+1
          if out == some [] then only := only+1
          n := n+1
    IO.println s!"{tag},{data.length},{test.length},{sizes},{n},{ok},{n-ok},{only}"

end Experiments.NZFileStudy
