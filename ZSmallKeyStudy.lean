import RCompress.Formats.Zstd.Joint.PackedPosition

open RCompress Zstd Zstd.Joined Stored Compact Layout

def main : IO Unit := do
  IO.println "width,regions,rounds,tests,peak,occupied_bits"
  for (w,ws) in [(64,[4,4,2]),(128,[5,6]),(133,[5,5]),(134,[5,5])] do
    let data := table w
    let rounds := (data.size-1).log2+1
    let mut seen := 0
    let mut peak := 0
    for l in [:4097] do
      for c in [0,1,2,127,128,32511] do
        let i := 131072-l-3*c
        let late := if c == 0 then Late.raw else .pending (if c == 1 then 0 else 3) 2 l (c == 1)
        let x : Position := ⟨i,late,classify true i l c⟩
        let tag := Layout.encode w x
        unless scalar w rounds data i tag == x && parallel w ws data i tag == x &&
            tag.toNat == index w x do throw <| IO.userError "state"
        seen := seen+1
        peak := max peak tag.toNat
    IO.println s!"{w},{data.size},{ws.length},{seen},{peak},{peak.log2+1}"
