import RCompress.Formats.Zlib.Preset.CompiledGroup

namespace Experiments.NCGroupStudy

open RCompress RCompress.LZ RCompress.Zlib RCompress.Zlib.Preset

open RCompress.Zlib.Preset.Signature

open RCompress.Zlib.Preset.Catalogue

def run : IO Unit := do
  IO.println "common,members,requested,found,others,code,answers"
  for i in [0,16,255,256,4095,4096,8192,16384,32768] do
    let t := List.replicate i (77:UInt8)
    let a := Preset.a t
    let b := Preset.z t
    let key := Adler.digest a
    for ds in [[],[a],[b,a],[[],a,b,a],[[7,0],a,b,b,a]] do
      let db := Catalogue.compile ds
      for j in [key,1,0] do
        let expected := Catalogue.bucket ds j
        match db j with
        | none =>
          unless expected == [] do throw <| IO.userError "missing"
          IO.println s!"{i},{ds.length},{j},false,0,0,0"
        | some p =>
          let ref := Group.scan (expected.headD []) expected.tail
          unless p.members == Catalogue.frozen expected && p.code == ref.code do
            throw <| IO.userError "summary"
          IO.println s!"{i},{ds.length},{j},true,{p.others.length},{p.code},{p.code+1}"

end Experiments.NCGroupStudy
