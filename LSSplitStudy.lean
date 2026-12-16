import RCompress.Formats.Brotli.Scalars.WordPartition

open RCompress Brotli Brotli.Scalars

def main : IO Unit := do
  IO.println "leadClass,n,groups,neededLast,actualLast,short"
  for b in ([65,128,191,192,219,224,239,240,247,248] : List UInt8) do
    for n in [:33] do
      let xs := List.replicate n b
      let ps := groups xs
      let final := ps.getLast?.getD []
      unless ps.flatten == xs && ps.length == (n+need b-1)/need b &&
          ps.all (fun p => !p.isEmpty && decide (p.length ≤ width p)) do
        throw <| IO.userError "groups"
      IO.println s!"{b.toNat},{n},{ps.length},{need b},{final.length},{n%need b != 0}"
