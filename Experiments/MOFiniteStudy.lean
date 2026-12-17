import RCompress.Formats.Brotli.Snapshots.Order.SmallCounter

namespace Experiments.MOFiniteStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Zeta

def run : IO Unit := do
  IO.println "labels,pages,layout,full,byteFull,wordFull,badByte,badWord"
  for n in [0,1,4,7] do
    for b in [0,1,254,255,256,257,4096,65535,65536,65537] do
      for kind in [:2] do
        let xs := if kind == 0 then List.replicate b (2^n-1)
                  else (List.range b).map fun i => (7*i+21)%2^n
        let a := natural.tabulate n xs
        let u := Zeta.byte.tabulate n xs
        let v := word.tabulate n xs
        let badU := (List.range (2^n)).countP fun m => natural.read a m != Zeta.byte.read u m
        let badV := (List.range (2^n)).countP fun m => natural.read a m != word.read v m
        let last := 2^n-1
        unless natural.read a last == b && Zeta.byte.read u last == b%256 &&
            word.read v last == b%65536 && (badU == 0) == (b < 256) &&
            (badV == 0) == (b < 65536) do throw <| IO.userError "counter overflow boundary"
        IO.println s!"{n},{b},{kind},{natural.read a last},{Zeta.byte.read u last},{word.read v last},{badU},{badV}"

end Experiments.MOFiniteStudy
