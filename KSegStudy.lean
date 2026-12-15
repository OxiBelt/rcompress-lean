import RCompress.Formats.Container.SegmentPeak

open RCompress RCompress.Container RCompress.Container.Stream Wire
namespace KSegStudy

def run (n k : Nat) : IO Unit := do
  let rows := (List.range n).map fun i =>
    Entry.mk (5+101*i) (List.replicate (3+(i*11)%7) (UInt8.ofNat i))
  let prior := rows.take k
  let after := rows.drop k
  let q := Debt.prior prior.reverse
  let dir := (Piece.directory ⟨0,rows⟩).put
  let input := Route.Body.initial 17 q
  let before := Occupancy.before Route.reader Pressure.active input
  let some (.directory debt) := Route.reader.finish input dir | throw <| IO.userError "read"
  let done := debt.volume
  let used := before dir
  let zeros := before (List.replicate dir.length 0)
  let bad := before (0::1::dir)
  let regular := before (10::dir.tail)
  unless done == Debt.bytes after && max used done == max q.volume done &&
      zeros == q.volume && bad == q.volume && regular == q.volume+(dir.length-1) do
    throw <| IO.userError "bill"
  IO.println s!"{n},{k},{dir.length},{q.volume},{done},{used},{max used done},{zeros},{regular}"

end KSegStudy

def main : IO Unit := do
  IO.println "rows,before,body,old_keys,new_keys,precommit,peak,pad,ordinary"
  for n in [0,1,2,5,10,32,128,256] do
    for k in [0,1,n/3,n/2,n-1,n].eraseDups do
      if k ≤ n then KSegStudy.run n k
