import RCompress.Formats.Deflate.Coupled.NibbleRoot

open RCompress Deflate.Coupled.Nibble Deflate.Coupled.Nibble.Probe

def main : IO Unit := do
  let rows := (List.finRange 242).map (fun a => (Packed.direct a).toArray)
  IO.println "root,classes,singletons,impossible_groups,feasible"
  for i in [:11] do
    let groups := (rows.map (fun r => r[i]?.getD 0)).eraseDups
    let mut singles := 0
    let mut fail := 0
    for v in groups do
      let xs := rows.filter (fun r => r[i]?.getD 0 == v)
      if xs.length == 1 then
        singles := singles+1
      else if !(List.range 11).any (fun j => (xs.map (fun x => x[j]?.getD 0)).eraseDups.length == xs.length) then
        fail := fail+1
    unless (fail == 0) == (i == 8) do throw <| IO.userError "root"
    IO.println s!"{i},{groups.length},{singles},{fail},{fail == 0}"
