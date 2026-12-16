import RCompress.Formats.Brotli.Reference.UniqueTables

open RCompress Brotli Brotli.Encode Brotli.Singleton Shared Brotli.Singleton.Boundary

def main : IO Unit := do
  IO.println "wordLists,recipeLists,context,counts,bytes,belowExclusive"
  for w in [1,2,3] do
    for r in [1,2,3] do
      for map in [0,64] do
        let k := 2097241+138+w*131100+r*769+map
        unless (decide (k < exclusiveSize)) == (w == 1 && r == 1) do
          throw <| IO.userError "capacity"
        IO.println s!"{w},{r},{map},{w*r},{k},{decide (k < exclusiveSize)}"
