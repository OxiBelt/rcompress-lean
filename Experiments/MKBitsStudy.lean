import RCompress.Formats.Brotli.Snapshots.LabelMinimum

namespace Experiments.MKBitsStudy

open RCompress Brotli Brotli.Segment Brotli.Snapshots

open RCompress.Brotli.Snapshots.Palette

def run : IO Unit := do
  IO.println "entries,distinct,width,bytes,unused,underwidthAliases,orders"
  for n in [:130] do
    let xs := ((List.range n).map UInt64.ofNat) ++
      ((List.range (n/2)).map fun i => UInt64.ofNat (2*i))
    let book := Palette.support xs
    let w := Snapshots.bits n
    let mut bytes := 0
    for table in [book,book.reverse] do
      let vals := Palette.ranks table xs
      let packed := Wire.Narrow.compress vals
      bytes := packed.bytes.size
      unless packed.stride == w && bytes == (w*xs.length+7)/8 do
        throw <| IO.userError "width"
      for (x,i) in xs.zipIdx do
        unless table[packed.get i]? == some x do throw <| IO.userError "invert"
    let codes := (List.range n).map (fun x => x%2^(w-1))
    let missed := n-codes.eraseDups.length
    if n > 1 && missed == 0 then throw <| IO.userError "too narrow"
    IO.println s!"{xs.length},{n},{w},{bytes},{2^w-n},{missed},2"

end Experiments.MKBitsStudy
