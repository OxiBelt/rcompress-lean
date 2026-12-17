import RCompress.Formats.Brotli.Segmentation.StateMinimum

namespace Experiments.MBCapStudy

open RCompress Brotli Brotli.Segment

def run : IO Unit := do
  IO.println "operation,payload,states,singular,rotations,reachable,unreachable,fixed,variable"
  for (op,i) in [Rewrite.ferment,.shift 0,.shift 1,.shift 32768,.shift 65535].zipIdx do
    let d := Segment.width op
    let ss := (List.range (d^d)).filter (collision d)
    let turns := (List.range d).map (turn d)
    let all := algebra d
    unless ss.length+d == allSize op && ss.length+1 == fixedSize op &&
        (ss++turns).all all.contains && turns.eraseDups.length == d do
      throw <| IO.userError "algebra"
    let p := match op with | .shift k => k | _ => 0
    IO.println s!"{i},{p},{d},{ss.length},{d},{all.length},{d^d-all.length},{fixedSize op},{allSize op}"

end Experiments.MBCapStudy
