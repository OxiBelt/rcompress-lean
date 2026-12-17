import RCompress.Formats.Brotli.Snapshots.Order.ShortFrontier

namespace Experiments.MPSelectStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail

def run : IO Unit := do
  IO.println "unit,last,pages,families,one,two,three,strictMiddle"
  let domain := (List.range 3).flatMap fun p => (List.range 5).map fun w => (Point.mk (p+60) w)
  for (u,t) in [(1,8),(2,4),(2,6),(2,1),(4,8)] do
    for pages in [16,17,18] do
      let mut singles := 0
      let mut pairs := 0
      let mut triples := 0
      let mut rescued := 0
      for bits in [1:2^domain.length] do
        let ps := (domain.zipIdx.filter (fun kv => bits.testBit kv.2)).map Prod.fst
        if h : ps ≠ [] then
          let l := ps.minOn Point.leftCost h
          let r := ps.minOn Point.rightCost h
          let cost := fun x : Point => x.bytes u t pages
          let ref := cost (ps.minOn cost h)
          let mut found := cost l
          if l.another u t 4 then
            found := min found (cost r)
            if l.refineGap r u t pages then
              triples := triples+1
              let options := ps.filter fun x => x.last ≤ 2
              if nt : options ≠ [] then
                let mid := options.minOn Point.prior nt
                if cost mid < found then rescued := rescued+1
                found := min found (cost mid)
            else pairs := pairs+1
          else singles := singles+1
          unless found == ref do throw <| IO.userError "missed cheapest point"
        else throw <| IO.userError "empty"
      IO.println s!"{u},{t},{pages},{2^domain.length-1},{singles},{pairs},{triples},{rescued}"

end Experiments.MPSelectStudy
