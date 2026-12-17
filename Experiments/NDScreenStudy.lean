import RCompress.Formats.Zlib.Preset.AcceptedKeys

namespace Experiments.NDScreenStudy

open RCompress RCompress.LZ RCompress.Zlib RCompress.Zlib.Preset

open RCompress.Zlib.Preset.Signature

open RCompress.Zlib.Preset.Catalogue

open RCompress.Zlib.Preset.Catalogue.Project

def run : IO Unit := do
  IO.println "window,credit,tokens,candidates,viable,validKeys,keyBytes,kind"
  let histories : List Bytes := [[],[1],[1,2],[2,0,2],[1,2,1],[2,0,2],
    [0,1,2,1],[99,1,2,1],[12,17,18,19,20]]
  let imgs := Catalogue.frozen histories
  for n in [0,1,2,4,16] do
    let ts := List.replicate n (Token.copy 3 3)
    let x := (List.replicate n ([1,2,1]:Bytes)).flatten
    let t := Project.Task.mk ts (Wire.big 4 (Adler.digest x))
    for w in [2,3,4,256,32768] do
      let js := Project.positions t w
      for k in [0,x.length-1,x.length,x.length+1].eraseDups do
        let a := Project.summarize t w k imgs
        let accepted := imgs.filterMap (screen t w k js)
        let keys := accepted.eraseDups
        let kind := match a with
          | .absent => "empty" | .single _ => "one" | .ambiguous => "many"
        let expected := match keys with
          | [] => Answer.absent | [x] => .single x | _ => .ambiguous
        unless a == expected && keys.all (fun z => decide (z.length ≤ min w k)) do
          throw <| IO.userError "screen"
        IO.println s!"{w},{k},{n},{imgs.length},{accepted.length},{keys.length},{js.length},{kind}"

end Experiments.NDScreenStudy
