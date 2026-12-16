import RCompress.Formats.Zstd.Joint.LayoutRegion

open RCompress Zstd Zstd.Joined Stored Compact Layout

def main : IO Unit := do
  IO.println "width,groups,tests,observed_regions,max_group,max_run,max_seq"
  for w in [1,31,32,64,127,128,256,1024,4096] do
    let mut checks := 0
    let mut active := Array.replicate (Layout.groups w) false
    let mut largest := 0
    let mut run := 0
    let mut seq := 0
    for t in List.range 4097 ++ [33535,33536,33537,65536,131066] do
      for c in [0,1,2,128,4096,32512] do
        if t+3*c > 131072 then continue
        let i := 131072-t-3*c
        let late := if c == 0 then Late.raw else .pending (if c == 1 then 0 else 3) 2 t (c == 1)
        for u in [false,true] do
          let s : Position := ⟨i,late,classify u i t c⟩
          let placed := locate w s
          let g := placed.group
          unless g < Layout.groups w && decide (placed.data.Fits (Layout.bounds w g)) do
            throw <| IO.userError "region"
          checks := checks+1
          active := active.set! g true
          largest := max largest g
          run := max run placed.data.run
          seq := max seq placed.data.seq
    unless active.all id do throw <| IO.userError "untested region"
    IO.println s!"{w},{active.size},{checks},{active.toList.count true},{largest},{run},{seq}"
