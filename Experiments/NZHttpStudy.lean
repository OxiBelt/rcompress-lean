import RCompress.Algorithms.Reservation.ScheduledProfile

namespace Experiments.NZHttpStudy

open RCompress RCompress.LZ RCompress.LZ.Reservation
open RCompress.LZ.Reservation.Buffer
open RCompress.LZ.Reservation.Scheduled
open RCompress.Zstd RCompress.Zstd.SplitReplay RCompress.LZ.Reservation.Scheduled.Frames

def run : IO Unit := do
  IO.println "strategy,descriptors,admitted,refused,zeroOutput,splits,wideAccepted"
  for s in [Strategy.terminal,.minimax,.powers] do
    let mut pass := 0
    let mut wide := 0
    let mut checks := 0
    let mut empty := 0
    let allow := {Zstd.http with maxWindow := Zstd.windowSize 255}
    for wd in [0:256] do
      let wire := HTTP.emptyFrame (UInt8.ofNat wd)
      let expected : Option Bytes := if wd ≤ 104 then some [] else none
      let actual := Frames.decode s Zstd.http 0 wire
      unless actual == expected do throw <| IO.userError "profile"
      if actual.isSome then pass := pass+1
      if actual == some [] then empty := empty+1
      unless Frames.decode s allow 0 wire == some [] do throw <| IO.userError "wide"
      wide := wide+1
      for j in [0:wire.length+1] do
        let parts := [wire.take j,[],wire.drop j]
        unless Zstd.Incremental.file Zstd.http 0 parts == actual do throw <| IO.userError "cut"
        checks := checks+1
    IO.println s!"{repr s},256,{pass},{256-pass},{empty},{checks},{wide}"

end Experiments.NZHttpStudy
