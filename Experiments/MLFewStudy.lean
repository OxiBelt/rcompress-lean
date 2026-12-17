import RCompress.Formats.Brotli.Snapshots.Pages.SampleWindows

namespace Experiments.MLFewStudy

open RCompress RCompress.Brotli RCompress.Wire RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.Page

def run : IO Unit := do
  IO.println "length,period,headers,traffic,empty,lastStart,bytes"
  for n in [0,1,7,15,16,31,128,515,2048,32768,65535] do
    for p in [1,3,8,64,127,512] do
      if n > 2048 && p < 64 then continue
      let xs := (List.range n).map fun i => if (i/p)%3 == 1 then 0 else (i*31)%256
      let ss := Page.slabs p xs
      let some a := Narrow.flatten ss | throw <| IO.userError "limit"
      let mut offset := 0
      let mut blanks := 0
      let mut last := 0
      for (s,i) in ss.zipIdx do
        let header := Page.entry a i
        unless header%65536 == offset && header/65536 == s.stride &&
            IndexBits.needed (24*i) 24 == 3 do throw <| IO.userError "descriptor"
        if s.stride == 0 then blanks := blanks+1
        last := offset
        offset := offset+s.bytes.size
      unless offset == a.data.size do throw <| IO.userError "extent"
      IO.println s!"{n},{p},{ss.length},{3*ss.length},{blanks},{last},{offset}"

end Experiments.MLFewStudy
