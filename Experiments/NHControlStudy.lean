import RCompress.Formats.Zstd.Catalogue.CatalogueEcho
import RCompress.Formats.Zstd.Catalogue.MixedDictionaries

namespace Experiments.NHControlStudy

open RCompress RCompress.Zstd RCompress.Zstd.Catalogue

def run : IO Unit := do
  IO.println "id,distance,length,dictionaryHex,wireHex,outputHex,pairID,pairLength"
  let hex := fun xs : Bytes =>
    let digits := "0123456789abcdef".toList.toArray
    String.ofList (xs.flatMap fun x =>
      [digits[x.toNat/16]?.getD '?',digits[x.toNat%16]?.getD '?'])
  let c := Contract.mk httpMax .inclusive .localUse (fun _ => none)
  for id in [1,13,255,256,32767,32768,43013,65535,65536,2^31-1,2^31,2^32-1] do
    let other := if id == 43013 then 1 else 43013
    let right : Bytes := List.replicate 8 89
    for distance in [1,3,8,16] do
      let data := (List.range 16).map (fun i => (i*19+id%251+7).toUInt8)
      let one := namedFile id distance data
      let two := namedFile other 1 right
      let .formatted dict := one.src | throw <| IO.userError "type"
      let .ok s := provision c [one,two] | throw <| IO.userError "validated pair"
      for n in [3,7,17,64] do
        let some a := Dict.Echo.command id n | throw <| IO.userError "first"
        let some b := Dict.Echo.command other 9 | throw <| IO.userError "second"
        let expected := Dict.Echo.target data distance n
        let pair := expected ++ List.replicate 9 89
        let parts := (a++b).map (fun x => [x])
        unless (s.file n [a]).toOption == some expected &&
            (s.file (n+9) parts).toOption == some pair && !(s.file (n+8) parts).isOk do
          throw <| IO.userError "mixed series"
        IO.println s!"{id},{distance},{n},{hex dict},{hex a},{hex expected},{other},{pair.length}"

end Experiments.NHControlStudy
