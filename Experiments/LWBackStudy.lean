import RCompress.Formats.Shared.Compile
import RCompress.Formats.Shared.Search.RankDriven

namespace Experiments.LWBackStudy

open RCompress Brotli Brotli.Scalars Shared Shared.Search

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "words"
  let w := s.dict.words
  let fs : List Family := [.fixed .identity,.fixed (.omitFirst 7),.fixed (.first .ferment),
    .moving false,.moving true]
  IO.println "length,population,family,probes,accepted,earlier,rankChecks,wordChecks,direct"
  let rs : List Row := [(65535,12),(1,8),(32768,4),(0,6),(32768,2)]
  for n in [4,5,8,11,14,16,18,21,24] do
    let b : Bank := ⟨population w.depths n,w.fetch n⟩
    for (f,c) in fs.zipIdx do
      let tab := b.compile f
      let post := ranks rs
      let mut ok := 0
      let mut earlier := 0
      for i in [0,b.size/2,b.size-1] do
        for (p,r) in rs do
          let out := (f.op p).run (b.word i)
          for ys in [out,out++[0]] do
            let q := byRank b.size tab f rs ys
            unless q == byWord b f post ys && q == product b f rs ys do
              throw <| IO.userError "rank"
            if q.isSome then ok := ok+1
            if ys == out then
              let some j := q | throw <| IO.userError "target"
              if j < b.id i r then earlier := earlier+1
        pure ()
      IO.println s!"{n},{b.size},{c},30,{ok},{earlier},{30*rs.length},{30*b.size},{30*b.size*rs.length}"

end Experiments.LWBackStudy
