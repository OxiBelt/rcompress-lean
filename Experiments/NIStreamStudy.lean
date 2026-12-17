import RCompress.Formats.Zstd.Catalogue.CatalogueEcho
import RCompress.Formats.Zstd.Catalogue.Relabel.DefaultChoice
import RCompress.Formats.Zstd.Catalogue.Relabel.WholeRewrite

namespace Experiments.NIStreamStudy

open RCompress RCompress.Zstd RCompress.Zstd.Catalogue RCompress.Zstd.Catalogue.Relabel

def run : IO Unit := do
  IO.println "source,target,pattern,wire,rewritten,grants,success,semanticFailure"
  let c := Contract.mk httpMax .inclusive .localUse (fun _ => none)
  let skipped := Wire.little 4 0x184d2a52 ++ Wire.little 4 0
  let x : Bytes := [1,2,3,4,5,6,7,8,9]
  for i in [1,256,65536,2^32-1] do
    let source := namedFile i 3 x
    let .ok a := provision c [source] | throw <| IO.userError "source"
    for j in [0,1,255,65536] do
      let .ok b := provision c [Relabel.assign j source.src] | throw <| IO.userError "receiver"
      let some echo := Dict.Echo.command i 7 | throw <| IO.userError "command"
      let store := Dict.frame i [selectBlock true x] true x
      let bad := store.set (store.length-1) (store.getLast?.getD 0 + 1)
      let convert := Relabel.rewrite a.settings b.settings (fun _ => j)
      for (mode,wire) in [("single",echo),("pair",echo++store),("skips",skipped++echo++skipped),
          ("corrupt",echo++skipped++bad),("empty",[]),("cut",echo.dropLast)] do
        let result := convert wire
        unless result.isSome == (mode != "empty" && mode != "cut") do
          throw <| IO.userError "syntax distinction"
        if let some ys := result then
          let mut ok := 0
          let mut failed := 0
          for k in [0,6,7,8,15,16,17,64] do
            let original := Zstd.decode a.settings k wire
            let next := Zstd.decode b.settings k ys
            unless original == next do throw <| IO.userError "stream"
            if next.isSome then ok := ok+1 else failed := failed+1
          if mode == "corrupt" && ok != 0 then throw <| IO.userError "checksum"
          IO.println s!"{i},{j},{mode},{wire.length},{ys.length},{ok+failed},{ok},{failed}"

end Experiments.NIStreamStudy
