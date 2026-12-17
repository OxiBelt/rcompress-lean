import RCompress.Formats.Zstd.Decoder
import RCompress.Formats.Zstd.Catalogue.PublicProfiles

namespace Experiments.NHScopeStudy

open RCompress RCompress.Zstd RCompress.Zstd.Catalogue

def run : IO Unit := do
  IO.println "id,reserved,local,strict,noAssignment,assigned,changed"
  for id in [0,1,13,32766,32767,32768,32769,65535,65536,2^31-1,2^31,2^31+1,2^32-1] do
    let a := Source.raw id (List.replicate 8 11)
    let b := Source.raw id (List.replicate 8 12)
    let req := fun scope entry => Contract.mk httpMax .rfc scope (fun x => if x == id then entry else none)
    let localOK := approval (req .localUse none) id a
    let strict := approval (req .strict (some a)) id a
    let missing := approval (req .assigned none) id a
    let bound := approval (req .assigned (some a)) id a
    let changed := approval (req .assigned (some a)) id b
    let reserved := decide (0 < id ∧ (id < 32768 ∨ 2147483648 ≤ id))
    unless localOK && bound && (strict == !reserved) && missing == strict && changed == strict do
      throw <| IO.userError "distribution profile"
    IO.println s!"{id},{reserved},{localOK},{strict},{missing},{bound},{changed}"

end Experiments.NHScopeStudy
