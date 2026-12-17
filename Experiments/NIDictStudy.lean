import RCompress.Formats.Zstd.Dict.DictFlat
import RCompress.Formats.Zstd.Catalogue.Relabel.DictionaryAlias

namespace Experiments.NIDictStudy

open RCompress RCompress.Zstd RCompress.Zstd.Catalogue RCompress.Zstd.Catalogue.Relabel

def run : IO Unit := do
  IO.println "original,new,rule,files,bytes,changedOctets,bodyChanged"
  for src in [1,13,32768,65536,2^32-1] do
    for dst in [1,13,255,256,32768,65535,65536,2^32-1] do
      for rule in [WindowRule.rfc,.inclusive] do
        let title := match rule with
          | .rfc => "rfc"
          | .inclusive => "inclusive"
        let mut bytes := 0
        let mut total := 0
        let mut count := 0
        for n in [8,9,17,32,128] do
          let data := (List.range n).map (fun i => (37*i+13).toUInt8)
          let file := Dict.make src data
          let rep := reissue dst file
          let some d := readDictionary rule rep | throw <| IO.userError "dictionary"
          unless rep == Dict.make dst data && rep.length == file.length &&
              rep.drop 8 == file.drop 8 && d.id == dst && d.content == data &&
              (readDictionary rule (reissue 0 file)).isNone do throw <| IO.userError "field"
          total := total+((file.zip rep).filter (fun ab => ab.1 != ab.2)).length
          count := count+1
          bytes := bytes+rep.length
        IO.println s!"{src},{dst},{title},{count},{bytes},{total},0"

end Experiments.NIDictStudy
