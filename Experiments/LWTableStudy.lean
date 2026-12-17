import RCompress.Formats.Shared.Compile
import RCompress.Formats.Shared.Search.WordDirectory

namespace Experiments.LWTableStudy

open RCompress Brotli Brotli.Scalars Shared Shared.Search

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "words"
  let w := s.dict.words
  let fs : List Family := [.fixed .identity,.fixed (.omitLast 4),.fixed (.all .ferment),
    .moving false,.moving true]
  IO.println "size,words,family,keys,bytes,duplicates,probes"
  for n in [4:25] do
    let b : Bank := ⟨population w.depths n,w.fetch n⟩
    for (f,j) in fs.zipIdx do
      let tab := b.compile f
      unless footprint tab == tab.size*f.extent n && tab.size ≤ b.size do
        throw <| IO.userError "charge"
      for i in [:b.size] do
        let p : Parameter := ⟨(i*257+32768)%65536,Nat.mod_lt _ (by decide)⟩
        let out := (f.op p).run (b.word i)
        let some k := tab[request (f.target out) p]? | throw <| IO.userError "entry"
        unless k ≤ i && (f.op p).run (b.word k) == out do throw <| IO.userError "position"
      IO.println s!"{n},{b.size},{j},{tab.size},{footprint tab},{b.size-tab.size},{b.size}"

end Experiments.LWTableStudy
