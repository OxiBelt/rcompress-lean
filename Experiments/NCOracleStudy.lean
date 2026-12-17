import RCompress.Formats.Zlib.Preset.AllowedPresets

namespace Experiments.NCOracleStudy

open RCompress RCompress.LZ RCompress.Zlib RCompress.Zlib.Preset

open RCompress.Zlib.Preset.Signature

open RCompress.Zlib.Preset.Catalogue

def run : IO Unit := do
  let h := Zlib.Header.make 0 true
  let a : Bytes := [1,2,1]
  let b : Bytes := [2,0,2]
  let c : Bytes := [9,8,7]
  let inputs := [Preset.echo h a,Preset.echo h c,h.bytes ++ Preset.envelope a Preset.vacant [],
    Zlib.encode a,Zlib.encode [],[],[120,32],h.bytes ++ Preset.envelope b (Preset.probe 0) [2,2,2]]
  IO.println "members,mask,credits,checks,none,single,ambiguous,stable"
  for mask in [:16] do
    let ds := ([a,b,c,a].zipIdx.filter fun e => mask.testBit e.2).map Prod.fst
    let mut empty := 0
    let mut hit := 0
    let mut many := 0
    for src in inputs do
      for k in [0,2,3,4] do
        let r := Catalogue.oracle ds k src
        unless r == Catalogue.oracle ds.reverse.eraseDups k src do throw <| IO.userError "order"
        let outputs := ((none :: ds.map some).filterMap (fun d => Zlib.decode d k src)).eraseDups
        match r with
        | .absent =>
          unless outputs == [] do throw <| IO.userError "miss"
          empty := empty+1
        | .single x =>
          unless outputs == [x] do throw <| IO.userError "hit"
          hit := hit+1
        | .ambiguous =>
          unless outputs.length ≥ 2 do throw <| IO.userError "conflict"
          many := many+1
    IO.println s!"{ds.length},{mask},{4},{inputs.length*4},{empty},{hit},{many},true"

end Experiments.NCOracleStudy
