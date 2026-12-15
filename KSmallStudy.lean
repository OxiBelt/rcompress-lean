import RCompress.Formats.Container.SparseDirectory

open RCompress RCompress.Container RCompress.Container.Stream

namespace KSmallStudy

def cases (p : Profile) : List (String × Bytes × Nat) :=
  let short := Store.piece []
  let last := Piece.footer ⟨0,0⟩
  let ext := Frame.put (p.convention.encode true)
  [("compact",Store.compact p [],3),("tail",ext [short,last],3),
   ("before",ext [short,.padding 4,last],4),
   ("after",ext [short,last,.padding 5],if p.paddingAfterFooter then 5 else 99),
   ("indexed",Pressure.Fill.wire p.convention 8,8),
   ("short-index",ext [short,.directory ⟨0,[]⟩,.footer ⟨0,9⟩],99),
   ("header-only",ext [last],99)]

def run (std : Brotli.Standard) (p : Profile) (label : String) (bytes : Bytes) (minCap : Nat) : IO Unit := do
  let mut bits := 0
  for cap in [:11] do
    let a := Extraction.decode {profile := p} std 0 cap [bytes]
    let b := Packed.decode false {profile := p} std 0 cap (bytes.map fun x => [x])
    unless a == b && a.isSome == (minCap ≤ cap) do
      throw <| IO.userError s!"threshold {label} {cap}"
    if a.isSome then bits := bits+2^cap
  IO.println s!"{p.convention == .ordering},{p.paddingAfterFooter},{label},{bytes.length},{bits}"

end KSmallStudy

def main : IO Unit := do
  let some std := Brotli.standard | throw <| IO.userError "tables"
  IO.println "ordering,trailing,case,wire,cap_mask_through_10"
  for conv in [Convention.main,.ordering] do
    for trailing in [false,true] do
      let p := Profile.mk conv trailing
      for (name,xs,k) in KSmallStudy.cases p do KSmallStudy.run std p name xs k
