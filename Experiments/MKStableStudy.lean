import RCompress.Formats.Brotli.Snapshots.StableLabels

namespace Experiments.MKStableStudy

open RCompress Brotli Brotli.Segment Brotli.Snapshots

open RCompress.Brotli.Snapshots.Palette

open RCompress.Brotli.Snapshots.Palette.Online

def run : IO Unit := do
  IO.println "entries,known,fresh,appendChanges,prependChanges,missIndex"
  for n in [:257] do
    let xs := (List.range n).map fun i => UInt64.ofNat (i*13+7)
    let book := xs.toArray
    let mut change := 0
    let mut moved := 0
    for x in xs do
      let i := book.idxOf x
      unless i == xs.idxOf x && i < n do throw <| IO.userError "index"
      if (book.push 0).idxOf x != i then change := change+1
      if (0::xs).idxOf x != i then moved := moved+1
    unless change == 0 && moved == n && book.idxOf 0 == n &&
        (book.push 0).idxOf 0 == n do throw <| IO.userError "stability"
    IO.println s!"{n},{n},1,{change},{moved},{book.idxOf 0}"

end Experiments.MKStableStudy
