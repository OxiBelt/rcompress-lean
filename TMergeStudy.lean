import RCompress.Formats.Container.DirectoryMerge

open RCompress RCompress.Container RCompress.Container.Activation
open RCompress.Container.Placement RCompress.Container.Placement.Streams
open RCompress.Container.Placement.Streams.Examples

def main : IO Unit := do
  IO.println "rows,spacing,repeat_moves,addresses,events,sort_tests,merge_tests,sweep_tests,limit,extent"
  for n in [0,1,2,4,8,16,32,64,128,256,512,1024] do
    for spacing in [4,127,128,16383,2097151,2^34] do
      for echo in [false,true] do
        let t := shape n spacing echo
        let xs := events t
        let ordered := orderedEvents t
        let work := compares t
        let sweepTests := probes frame (staticPart t) ordered
        let m := (moving t).length
        let cost := reference xs
        unless ordered == arrange xs && ordered.length == 8*m && work ≤ 25*m &&
            work+sweepTests ≤ 33*m && Streams.write t == Placement.write t &&
            candidate t == Placement.solve t do throw <| IO.userError "tree"
        IO.println s!"{n},{spacing},{echo},{m},{xs.length},{cost},{work},{sweepTests},{33*m},{candidate t}"
