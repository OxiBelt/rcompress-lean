import RCompress.Formats.Brotli.Segmentation.GatherByte

namespace Experiments.MDGatherStudy

open RCompress Brotli Brotli.Segment

open Brotli.Segment.Lane

def run : IO Unit := do
  IO.println "mode,source,bytes,reads,maxWidth,maxBefore,maxAfter,lanes"
  let tests : List Bytes := [[],[255],[240],[240,0,1],[240,0,1,2],
    [240,240,240,240,241,244,231,221],List.replicate 31 97,List.replicate 31 224,
    List.replicate 31 246,(List.range 256).map UInt8.ofNat]
  for (op,k) in [Rewrite.ferment,.shift 1,.shift 32768,.shift 65535].zipIdx do
    for (xs,id) in tests.zipIdx do
      let marks := (flags op 0 xs).toArray
      let data := xs.toArray
      let mut reads := 0
      let mut hi := 0
      let mut before := 0
      let mut after := 0
      for i in [:xs.length] do
        let j := anchor marks i
        let n := (fragment op data j).length
        unless j ≤ i && i-j < n && j+n ≤ xs.length && n ≤ 4 do
          throw <| IO.userError "bounds"
        reads := reads+n
        hi := max hi n
        before := max before (i-j)
        after := max after (j+n-1-i)
      for every in [false,true] do
        let direct := (applyUnits op every xs).toArray
        for i in [:xs.length] do
          let r := atByte op every data marks i
          unless r.isSome && r == direct[i]? do throw <| IO.userError "gather"
      IO.println s!"{k},{id},{xs.length},{reads},{hi},{before},{after},{xs.length*2}"

end Experiments.MDGatherStudy
