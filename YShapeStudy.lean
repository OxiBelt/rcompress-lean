import RCompress.Formats.Zstd.Reverse.BoundaryPacking

open RCompress LZ Zstd Backward

def main : IO Unit := do
  IO.println "kind,shapes,viable,one_case,agrees,different,duplicate_codes"
  let fields := none :: [0,1,2,3,4].map some
  let states : List Need := none :: fields.flatMap (fun x => fields.flatMap (fun y =>
      fields.map fun z => some ⟨x,y,z⟩))
  for d in [:6] do
    let mut viable := 0
    let mut one := 0
    let mut same := 0
    let mut diff := 0
    let mut total := 0
    let mut enc := []
    let mut out := []
    for q in states do
      for v in [:10] do
        let z : Boundary := ⟨q,q⟩
        let t := if d = 0 then Token.lit 42 else Token.copy d 3
        let key := earlier t v z
        let ref := z.prepend t v
        unless expand key == ref && key.isSome == ref.live do
          throw <| IO.userError "boundary"
        total := total+1
        if key.isSome then
          viable := viable+1
          if ref.fresh.isNone then one := one+1
          if ref.fresh == ref.afterLiteral then same := same+1 else diff := diff+1
          enc := key::enc
          out := ref::out
    let overlap := enc.eraseDups.length-out.eraseDups.length
    IO.println s!"{d},{total},{viable},{one},{same},{diff},{overlap}"
