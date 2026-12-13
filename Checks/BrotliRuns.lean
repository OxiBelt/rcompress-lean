import Checks.Common

namespace Checks
open RCompress Brotli Run Wire

def brotliRuns : IO Unit := do
  let population := List.range 256
  let some standard := Brotli.standard | throw <| IO.userError "RFC data"
  for (header,size) in [(uniformHeader,42),(FlatBook.directHeader,32),(FlatBook.optimalHeader,28)] do
    verify "flat alphabet size" (header.length == size)
    let some (c,[]) := (prefixCode 256).run header | throw <| IO.userError "flat code"
    verify "canonical bytes" (population.all (fun i => c.word i == high 8 i))
    let cmd := Uniform.fillCommand 256
    let stream := pack (false :: (Uniform.finalHeader 256 ++ Uniform.controls false ++ header ++
      Uniform.leaf 704 (tagOf cmd) ++ Uniform.leaf 64 0 ++ tailOf cmd ++ population.flatMap (high 8)))
    verify "flat body" (decompress standard 256 stream == some (population.map UInt8.ofNat))
    verify "over limit" (decompress standard 255 stream == none)
  for w in [0,8,3] do
    let r := radix (tag w)
    for n in [1:1129] do
      for d in [1:6] do
        for b in [1:6] do
          let q := b+extraBits (tag w)
          let m := minimum 8 w
          let f := price r n m d q
          let some k := best r n m ⟨some d,some q⟩ | throw <| IO.userError "missing price"
          verify "one comparison" (f k == f (threshold r n m d q))
  IO.println "Brotli flat headers and 84600 threshold comparisons passed"

end Checks
