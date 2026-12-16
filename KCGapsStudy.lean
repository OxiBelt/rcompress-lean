import RCompress.Formats.Deflate.Coupled.GapGeometry

open RCompress Deflate.Coupled.Band

def main : IO Unit := do
  IO.println "longs,quota,tail,positions,allocations,after_allocations"
  for l in [1:4] do
    for q in [2:26] do
      for tail in [1,2,8,16] do
        let mut positions := 0
        let mut allocations := 0
        let mut after := 0
        for i in [:256] do
          let mut valid := false
          for a in [:l+1] do
            for b in [:l-a+1] do
              let c := l-a-b
              if i-138*a+(255-i-138*b)+(tail-138*c)+2 > q then continue
              valid := true
              allocations := allocations+1
              if c > 0 then after := after+1
          if valid then positions := positions+1
        unless l > 2 || after == 0 do throw <| IO.userError "after"
        IO.println s!"{l},{q},{tail},{positions},{allocations},{after}"
