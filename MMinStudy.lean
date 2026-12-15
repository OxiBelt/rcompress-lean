import RCompress.Formats.Container.SpellingDominance

open RCompress RCompress.Container Placement Joint Joint.Spelling
open RCompress.Container.Stream.Pressure Experiments.Box

namespace MMinStudy

def fixtures : List (String × List Piece) :=
  [("three",Joint.Examples.triple),
   ("moving",[Store.piece (List.replicate 110 1),Store.piece [],Store.piece []]),
   ("echo",[metadata .metadata [],Store.piece [1,2,3],metadata (.repeated false) []]),
   ("padded",[.padding 120,Store.piece [],Store.piece [2,3,4]])]

def run (spec : Brotli.Standard) (name : String) (ps : List Piece) (i : Nat) : IO Unit := do
  let g := Batch.gap ps i
  unless g.allowed do return
  let some d := g.pick | throw <| IO.userError "index"
  let baseline := canonical g d
  let mut n := 0
  let mut equal := 0
  let mut plain := 0
  let mut saves := 0
  let mut maxBytes := 0
  let mut maxReads := 0
  for w in [1:10] do
    for u in [1:10] do
      for report in [true,false] do
        let b := Samples.make g w u report
        let xs := b.bytes g {}
        unless inspect {} xs == some (b.record g {}) do continue
        n := n+1
        let tie := (baseline.bytes g {}).length == xs.length
        if tie then equal := equal+1
        if (extract {} spec 2048 xs).isSome then plain := plain+1
        for r in [Reader.pocket,Reader.fixed,Reader.stream] do
          let h := baseline.measure r g {}
          let x := b.measure r g {}
          unless decide (Trade.Covers h x) && (h == x) == tie do
            throw <| IO.userError "dominance"
          maxBytes := max maxBytes (x.bytes-h.bytes)
          maxReads := max maxReads (x.available-h.available)
          if r == .stream && h.queue < x.queue then saves := saves+1
  IO.println s!"{name},{i},162,{n},{plain},{equal},{saves},{maxBytes},{maxReads}"

end MMinStudy

def main : IO Unit := do
  let some std := Brotli.standard | throw <| IO.userError "tables"
  IO.println "workload,query,tried,admitted,extracted,ties,stream_saving,max_file_saving,max_read_saving"
  for (name,ps) in MMinStudy.fixtures do
    for i in [:ps.length+1] do MMinStudy.run std name ps i
