import RCompress.Formats.Brotli.Snapshots.Order.PartialRow

namespace Experiments.MPVectorStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Tail

def run : IO Unit := do
  IO.println "unit,labels,earlier,last,pages,eligible"
  for u in [1,2,4,8,128,4096] do
    let p := 8*u
    for n in [0,1,p-1,p,p+1,2*p-1,2*p,2*p+1,129,260,32767,32768] do
      let xs := (List.range n).map fun i => (i*71+9)%16
      let f := family u xs
      let join := f.earlier.flatten ++ f.terminal
      unless join == xs && f.terminal.length ≤ p && f.earlier.all (fun y => y.length == p) &&
          (n == 0 || f.earlier++[f.terminal] == Page.splitRows p xs) &&
          (n > 32768 || decide f.Room) do throw <| IO.userError "split"
      IO.println s!"{u},{n},{f.earlier.length},{f.terminal.length},{f.pages},{decide f.Room}"

end Experiments.MPVectorStudy
