import RCompress.Formats.Zstd.Dict.DictEnvelope
import RCompress.Formats.Zstd.Catalogue.Relabel.BodySegments

namespace Experiments.NIFrameStudy

open RCompress RCompress.Zstd RCompress.Zstd.Catalogue RCompress.Zstd.Catalogue.Relabel

def run : IO Unit := do
  IO.println "firstID,newID,heads,tails,comparisons,shorter,larger"
  let a : Bytes := [3,1,4,1,5,9,2]
  let skip := Wire.little 4 0x184d2a50 ++ Wire.little 4 3 ++ [1,7,9]
  for src in [0,1,777,2^31] do
    for dst in [0,1,256,65536] do
      let cases := [skip,Dict.frame src [selectBlock true []] false [],
        Dict.frame src [selectBlock true a] true a,
        Dict.frame src [selectBlock false a,selectBlock true a] true (a++a)]
      let tails := [[],[0,1,255],skip,encodePlain a,skip++skip]
      let mut small := 0
      let mut large := 0
      for xs in cases do
        let some (fr,[]) := readFrame xs | throw <| IO.userError "frame"
        let expected := if xs == skip then some xs else Relabel.patch dst xs
        for tail in tails do
          let ys := prefixBytes (fun _ => dst) fr (xs++tail)
          unless some ys == expected && ys.length+fee id fr ≤ xs.length+fee (fun _ => dst) fr do
            throw <| IO.userError "prefix"
          if ys.length < xs.length then small := small+1
          if xs.length < ys.length then large := large+1
      IO.println s!"{src},{dst},{cases.length},{tails.length},{cases.length*tails.length},{small},{large}"

end Experiments.NIFrameStudy
