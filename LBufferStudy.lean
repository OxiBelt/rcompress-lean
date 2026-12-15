import RCompress.Formats.Container.DirectoryBuffers

open RCompress RCompress.Container RCompress.Container.Stream Experiments.Box

namespace LBufferStudy

def input (n k : Nat) := Placement.Split.mk (List.replicate k (data .whole []))
  (List.replicate (n-k) (data .whole []))

def source (n k : Nat) := (input n k).emit {}

def run (name : String) (xs : Bytes) : IO Unit := do
  let mut complete := 0
  let mut observed := 0
  let mut due := 0
  let mut priorPeak := 0
  let mut postPeak := 0
  let mut tight := 0
  for i in [5:xs.length+1] do
    let ys := xs.take i
    if let some f := Frame.parse ys then
      let cap := Extraction.peak f.chunks
      let q := f.entries.foldl Debt.step Debt.start
      let used := q.volume
      let count := q.live.length
      unless used+5 ≤ i && 2*count+5 ≤ i do throw <| IO.userError "resident"
      complete := complete+1
      match q with
      | .prior _ =>
        unless 3*count ≤ used do throw <| IO.userError "prefix"
        observed := observed+1
        priorPeak := max priorPeak used
      | .due .. =>
        unless 2+2*count+used ≤ cap && 8+2*count+used ≤ i do
          throw <| IO.userError "directory"
        if 2+2*count+used == cap then tight := tight+1
        postPeak := max postPeak used
        due := due+1
      | .mismatch => pure ()
  IO.println s!"{name},{xs.length},{complete},{observed},{due},{priorPeak},{postPeak},{tight}"

end LBufferStudy

def main : IO Unit := do
  IO.println "family,bytes,boundaries,before,after,before_peak,after_peak,cap_ties"
  LBufferStudy.run "zero-head" Debt.raw
  for n in [1,2,4,8,16,32] do
    for k in [0,n/2,n].eraseDups do
      let some xs := LBufferStudy.source n k | throw <| IO.userError "writer"
      LBufferStudy.run s!"{n}-{k}" xs
  for (label,xs) in LayoutTests.files {} do LBufferStudy.run label xs
