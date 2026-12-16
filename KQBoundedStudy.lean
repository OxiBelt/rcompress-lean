import RCompress.Formats.Zstd.Templates.Schedule.StreamBoundary

open RCompress Zstd.Templates.Schedule

def main : IO Unit := do
  IO.println "requested,clipped,sizes,maxBatches,maxResidentBlocks,maxPaidCuts"
  for h in [0,1,2,3,4,7,8,15,16,17,48,257,1024] do
    let w := max h 1
    let mut batches := 0
    let mut blocks := 0
    let mut cuts := 0
    for n in [:258] do
      let xs : List Bytes := (List.range n).map fun i => [UInt8.ofNat i]
      let bs := divide h xs
      unless bs.flatten == xs && bs.all (fun p => !p.isEmpty && decide (p.length ≤ w)) &&
          bs.length == (n+w-1)/w do throw <| IO.userError "division"
      batches := max batches bs.length
      blocks := max blocks (((bs.map List.length).max?).getD 0)
      cuts := max cuts (bs.length-1)
    IO.println s!"{h},{w},258,{batches},{blocks},{cuts}"
