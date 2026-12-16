import RCompress.Formats.Zstd.Templates.Schedule.BestInstall

open RCompress Zstd.Templates.Schedule
def main : IO Unit := do
  IO.println "start,width,raw,common,proposals,actual,enumerated"
  for i in [0,4,34,98,110,180,224] do
    for w in [0,1,4,8,16] do
      let live := ((List.finRange 241).drop i).take w
      let f : Profile := ⟨⟨7,[]⟩,fun a => ⟨7+(a.val%5),[]⟩⟩
      for n in [9,10,12,18,32,256] do
        let j : Job := ⟨n,10,live⟩
        let winner := choose f j 0 (active j)
        let expected := (7::live.map (fun a =>
          (f.best (some a)).saved+(n-10)-charge none a)).max?.getD 0
        unless winner.saved == expected do throw <| IO.userError "maximum"
        IO.println s!"{i},{w},{n},7,{(active j).length},{winner.saved},{expected}"
