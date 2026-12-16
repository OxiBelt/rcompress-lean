import RCompress.Formats.Zstd.Joint.FeasibleMaximum

open RCompress Zstd.Joined Stored Compact Box Compact.Context

def main : IO Unit := do
  IO.println "position,pairs,full_factor_tests,guard_only,accepted,more_than_box"
  for i in [0,1,3,4,8,16,32,127,4096,131072] do
    let mut count := 0
    let mut screened := 0
    let mut accepted := 0
    let mut more := 0
    let mut checks := 0
    for u in [false,true] do
      let data := [(0,0,0),(31,1,16),(32,1,13),(4095,126,32),(4096,127,127),
        (60,32511,31),(65535,32512,65535)]
      let entries := data.map fun (l,c,p) =>
        let s := if c == 0 then Late.raw else .pending (if c == 1 then 0 else 3) 1 p (c == 1)
        (⟨⟨i,s,classify u i l c⟩,[],110+l%11⟩ : Box.Ledger)
      for x in entries do
        for y in entries do
          let t := Compact.Context.cache u i x y
          for credit in ([-4,0,1,8,32,64] : List Int) do
            unless Compact.Context.project i t credit == control i t credit do
              throw <| IO.userError "maxima"
            checks := checks+1
          let a := fast u i x y
          unless a == reduced u i x y do throw <| IO.userError "decision"
          count := count+1
          if i < 4 || !Compact.Context.accept u i x y then screened := screened+1
          if a then accepted := accepted+1
          if a && !Box.check u i x y then more := more+1
    IO.println s!"{i},{count},{checks},{screened},{accepted},{more}"
