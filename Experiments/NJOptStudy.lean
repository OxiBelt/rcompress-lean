import RCompress.Formats.Zstd.Catalogue.Allocation.OrderedMinimum

namespace Experiments.NJOptStudy

open RCompress RCompress.Zstd RCompress.Zstd.Catalogue RCompress.Zstd.Catalogue.Relabel RCompress.Zstd.Catalogue.Allocation

def run : IO Unit := do
  IO.println "available,frequencies,assignments,tiedMinima,larger,maximumExcess"
  for m in [3:9] do
    let slots := [0,1,2,255,256,65535,65536,2^31].take m
    let mut groups := 0
    let mut tie := 0
    let mut worse := 0
    let mut gap := 0
    for u in [0:13] do
      for v in [0:u+1] do
        for w in [0:v+1] do
          groups := groups+1
          let best := invoice Relabel.charge [u,v,w] slots
          for a in slots do
            for b in slots do
              for c in slots do
                if a != b && b != c && c != a then
                  let paid := u*Relabel.charge a + v*Relabel.charge b + w*Relabel.charge c
                  unless best ≤ paid do throw <| IO.userError "global minimum"
                  gap := max gap (paid-best)
                  if paid == best then tie := tie+1 else worse := worse+1
    IO.println s!"{m},{groups},{tie+worse},{tie},{worse},{gap}"

end Experiments.NJOptStudy
