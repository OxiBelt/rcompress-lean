import RCompress.Formats.Container.Rolling.ExtractorAccount
import RCompress.Experiments.Archive

namespace Experiments.OEScopeStudy

open RCompress RCompress.Container.Rolling RCompress.LZ.Reservation.Scheduled

def run : IO Unit := do
  IO.println "fixture,wire,credit,packets,accepted,reads,turns,returned,matched"
  let some std := Brotli.standard | throw <| IO.userError "tables"
  let key := Highway.packet ((List.range 32).map UInt8.ofNat)
  let policy : Container.Policy := {key := some key}
  let coded := Experiments.Interrupt.five
  let raw := Brotli.store (List.replicate 512 39)
  let rich := Container.Builder.emit {} (Experiments.Box.annotated key)
  let ordinary := Experiments.Box.keepPair raw raw.length 1 511
  let early := Experiments.Box.keepPair coded 10 2 3
  let hidden := Experiments.Box.rawRepeat [1,2,3] 4096
  for (tag,wire) in [("keyed",rich),("stored",ordinary),("early",early),("hidden",hidden)] do
    let some f := Container.inspect policy.profile wire | throw <| IO.userError "structure"
    let debit := Container.declared f.entries
    for k in [debit,debit+7] do
      let mut runs := 0
      let mut r := 0
      let mut t := 0
      let mut count := 0
      for parts in [[wire],wire.map (fun x => [x]),[wire.take 7,[],wire.drop 7]] do
        for pol in [Strategy.terminal,.minimax,.powers] do
          let some (archive,rem) := Container.Rolling.decode pol policy std k wire.length parts |
            throw <| IO.userError "packets"
          let some (state,reads,turns) := audit pol policy std ({},k) f.entries |
            throw <| IO.userError "observer"
          unless deliver state == some (archive,rem) && turns ≤ reads && reads ≤ debit &&
              k == debit+rem do throw <| IO.userError "invoice"
          count := count+1
          r := reads
          t := turns
          runs := runs+1
      IO.println s!"{tag},{wire.length},{k},3,{count},{r},{t},{k-debit},{runs}"

end Experiments.OEScopeStudy
