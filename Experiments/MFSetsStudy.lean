import RCompress.Formats.Brotli.Segmentation.ObservationSets

namespace Experiments.MFSetsStudy

open RCompress Brotli Brotli.Segment

open Brotli.Segment.Tile Brotli.Segment.Lane

def observation (xs : Bytes) :=
  [Rewrite.ferment,.shift 12345].flatMap fun op =>
    (List.range (Segment.width op)).map fun q => (ending op q xs,flags op q xs)

def run : IO Unit := do
  let pairs := samples.map fun xs => (signature xs,observation xs)
  IO.println "class,pairs,sameExit,samePosition,sameBoth,different"
  for c in [:5] do
    let mut exit := 0
    let mut localMasks := 0
    let mut common := 0
    for (a,as') in (pairs.drop (125*c)).take 125 do
      for (b,bs') in pairs do
        unless (a == b) == (as' == bs') do throw <| IO.userError "signature"
        if a.1 == b.1 then exit := exit+1
        if a.2 == b.2 then localMasks := localMasks+1
        if a == b then common := common+1
    IO.println s!"{c},{125*pairs.length},{exit},{localMasks},{common},{125*pairs.length-common}"

end Experiments.MFSetsStudy
