import RCompress.Formats.Zstd.Catalogue.ParsedCatalogue

namespace Experiments.NHCompileStudy

open RCompress RCompress.Zstd RCompress.Zstd.Catalogue

def run : IO Unit := do
  IO.println "entries,stride,queries,hits,misses,valuesStored"
  let c := Contract.mk 131072 .rfc .localUse (fun _ => none)
  for n in [0,1,2,3,4,8,16,32,64,128,256,512,1024] do
    for stride in [1,2,7,256,65537] do
      let mk := fun i => Entry.mk (i*stride) (.raw (i*stride) (List.replicate 8 (i%251).toUInt8))
      let es := (List.range n).map mk
      let .ok t := Catalogue.compile c es | throw <| IO.userError "compile"
      let mut hits := 0
      let mut misses := 0
      for j in [0:n+2] do
        for k in [j*stride,j*stride+1] do
          let found := t[k]?
          let linear := es.find? (fun e => e.slot == k) |>.bind fun e => (openEntry c e).toOption
          let obs := fun (x : Dictionary) => (x.id,x.content)
          unless found.map obs == linear.map obs do throw <| IO.userError "wrong binding"
          if found.isSome then hits := hits+1 else misses := misses+1
      unless t.size == n do throw <| IO.userError "book size"
      IO.println s!"{n},{stride},{hits+misses},{hits},{misses},{t.size}"

end Experiments.NHCompileStudy
