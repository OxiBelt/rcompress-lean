import RCompress.Formats.Zstd.Catalogue.Allocation.ImplicitCounterexample

namespace Experiments.NJZeroStudy

open RCompress RCompress.Zstd RCompress.Zstd.Catalogue RCompress.Zstd.Catalogue.Relabel RCompress.Zstd.Catalogue.Allocation

def run : IO Unit := do
  IO.println "frameHex,dictionaryHex,originalHex,modifiedHex,wireBytes,decodedBytes"
  let hex := fun xs : Bytes =>
    let digits := "0123456789abcdef".toList.toArray
    String.ofList (xs.flatMap fun x =>
      [digits[x.toNat/16]?.getD '?',digits[x.toNat%16]?.getD '?'])
  let some first := play [] | throw <| IO.userError "original"
  let some second := play [differentDefault] | throw <| IO.userError "reassigned"
  let .formatted file := differentDefault.src | throw <| IO.userError "formatted"
  let some fs := readSeries 1 twoLiterals | throw <| IO.userError "read"
  unless first == [65,66,66,66,66] && second == [65,66,65,66,65] &&
      usable fs [65536] [0,1] == [1] && twoLiterals.length == 17 do
    throw <| IO.userError "default counterexample"
  IO.println s!"{hex twoLiterals},{hex file},{hex first},{hex second},{twoLiterals.length},{first.length}"

end Experiments.NJZeroStudy
