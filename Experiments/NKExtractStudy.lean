import RCompress.Formats.Container.Roundtrip
import RCompress.Formats.Brotli.Store
import RCompress.Formats.Brotli.Builtin
import RCompress.Formats.Container.Profiles.ConvertedArchive

namespace Experiments.NKExtractStudy

open RCompress RCompress.Container RCompress.Container.Profiles

def run : IO Unit := do
  IO.println "convention,trailing,files,attempts,accepted,onlyWithEdit"
  let some std := Brotli.standard | throw <| IO.userError "tables"
  for c in [Convention.main,.ordering] do
    let name := match c with
      | .main => "main"
      | .ordering => "ordering"
    for pad in [false,true] do
      let profile := Profile.mk c pad
      let p := Policy.mk profile none (fun _ => none) false false
      let mut total := 0
      let mut valid := 0
      let mut distinct := 0
      let mut files := 0
      for n in [0,1,2,13,31,127,256] do
        let x := (List.range n).map (fun i => (i*17+n).toUInt8)
        let list := [Store.wrap profile .raw x,Store.wrap profile (.br n) (Brotli.store x),
          Builder.emit profile [Store.piece x,.padding 0,Store.piece [19]],
          Builder.emit profile [Store.piece x,.padding 1,Store.piece x],
          Frame.signature++[c.encode true,3,2,0,0,3,10,0,0,0],[],
          (Store.wrap profile .raw x).dropLast]
        for xs in list do
          files := files+1
          for k in [0,n-1,n,n+1,2*n+1] do
            let baseline := extract p std k xs
            let adapted := extract (switched p) std k (Profiles.convert xs)
            unless baseline == adapted do throw <| IO.userError "archive"
            total := total+1
            if baseline.isSome then
              valid := valid+1
              if (extract (switched p) std (k+1000) xs).isNone then distinct := distinct+1
      unless valid == distinct do throw <| IO.userError "convention ambiguity"
      IO.println s!"{name},{pad},{files},{total},{valid},{distinct}"

end Experiments.NKExtractStudy
