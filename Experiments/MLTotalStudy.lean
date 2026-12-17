import RCompress.Formats.Brotli.Snapshots.Pages.SliceBudget

namespace Experiments.MLTotalStudy

open RCompress RCompress.Brotli RCompress.Wire RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.Page

def run : IO Unit := do
  IO.println "width,length,groups,used,smallest,largest,room,previousFits"
  for p in [1,3,8,16,24,32,48,64,128,256,2048] do
    for n in [0,1,p-1,p,p+1,3*p-1,3*p,3*p+3,2048,32767,32768] do
      let xs := (List.range n).map fun i => (i*i+56*i+3)%16
      let sections := Page.splitRows p xs
      let counts := sections.map List.length
      let short := counts.foldl min p
      let long := counts.foldl max 0
      let fits := decide ((sections.length-1)*p ≥ n)
      unless sections.flatten == xs && counts.sum == n && short > 0 && long ≤ p &&
          sections.length*p ≥ n && (n == 0 || !fits) do
        throw <| IO.userError "reassembly"
      IO.println s!"{p},{n},{sections.length},{counts.sum},{short},{long},{sections.length*p-n},{fits}"

end Experiments.MLTotalStudy
