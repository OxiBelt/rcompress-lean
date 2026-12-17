import RCompress.Formats.Brotli.Snapshots.IndexedLanguage

namespace Experiments.MJAtStudy

open RCompress Brotli Brotli.Segment Brotli.Snapshots

open RCompress.Brotli.Snapshots.Ordinal

def run : IO Unit := do
  IO.println "length,state,queries,branches,positions,invalid"
  for n in [:9] do
    let cells := Snapshots.counts n
    let cost := Snapshots.read cells
    for k in [:12] do
      let q := Snapshots.state k
      let rs := Snapshots.edges n q
      let book := (language (n+1) q).toArray
      let mut tests := 0
      for childState in rs do
        let lo := Ordinal.lower cost childState rs
        let tails := (language n childState).toArray
        for (z,i) in tails.zipIdx do
          let restored := Ordinal.locate cost rs (lo+i)
          unless book[lo+i]? == some (Snapshots.emit q z) &&
              restored == some (childState,i) do throw <| IO.userError "interval"
          tests := tests+1
      for miss in [book.size,book.size+1,book.size+255] do
        unless (Ordinal.locate cost rs miss).isNone do throw <| IO.userError "gap"
      unless tests == book.size do throw <| IO.userError "incomplete"
      IO.println s!"{n+1},{k},{tests+3},{rs.length},{book.size},3"

end Experiments.MJAtStudy
