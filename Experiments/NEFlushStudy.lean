import RCompress.Algorithms.Seeds.BorrowedFlush

namespace Experiments.NEFlushStudy

open RCompress RCompress.LZ RCompress.LZ.Seed

def run : IO Unit := do
  IO.println "window,prior,cuts,fixedReleaseLoss,peakRetained"
  for w in [0,1,2,3,4,8,16,32,64,256] do
    for n in ([0,1,3,w/2,w-1,w,w+1] : List Nat).eraseDups do
      let a := (List.range n).toArray.map (fun i => (7*i+1).toUInt8)
      let mut lost := 0
      let mut peak := 0
      for m in [0:w+3] do
        let x := (List.range m).map (fun i => (33*i+2).toUInt8)
        let t := (compact w a).append x
        let expected := retain w (a.toList++x)
        let q := t.drain w
        unless q.base.retained == expected && q.out.isEmpty &&
            q.base.cells.size == expected.length do throw <| IO.userError "flush"
        if t.release.base.retained != expected then lost := lost+1
        peak := max peak q.base.cells.size
      unless lost == (if n < w then w+2 else 0) do throw <| IO.userError "lost byte"
      IO.println s!"{w},{n},{w+3},{lost},{peak}"

end Experiments.NEFlushStudy
