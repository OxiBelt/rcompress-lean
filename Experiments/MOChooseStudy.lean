import RCompress.Formats.Brotli.Snapshots.Order.SetupMode

namespace Experiments.MOChooseStudy

open RCompress RCompress.Brotli RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.OrderDP

open RCompress.Brotli.Snapshots.OrderDP.Pages

open RCompress.Brotli.Snapshots.OrderDP.Pages.Zeta

def run : IO Unit := do
  IO.println "labels,reuses,pages,cap,selected,feasible,work,bytes,scan,grid,frontier"
  for n in [0,1,2,5,8,10,12,15,16] do
    for t in [1,5] do
      for b in [0,1,16,64,128,255,256,4096,65535,65536] do
        for cap in [0,2^n-1,2^n,2*2^n-1,2*2^n] do
          let r := Zeta.units
          let m := Mode.pick r n t b cap
          let options := [Mode.linear,.u8,.u16].filter fun a => decide (Mode.fitsBudget n b cap a)
          let score := Mode.work r n t b
          let space := Mode.bytes n
          let front := options.filter fun a => !(options.any fun d =>
            score d ≤ score a && space d ≤ space a && (space d < space a || score d < score a))
          unless front.contains m && options.all (fun d =>
              score m ≤ score d && (score m != score d || space m ≤ space d)) do
            throw <| IO.userError "selection"
          let title : Mode → String := fun a => match a with
            | .linear => "scan" | .u8 => "byte" | .u16 => "word"
          let names := String.intercalate "+" (front.map title)
          IO.println s!"{n},{t},{b},{cap},{title m},{options.length},{score m},{space m},{r.scan n t b},{r.grid n t b},{names}"

end Experiments.MOChooseStudy
