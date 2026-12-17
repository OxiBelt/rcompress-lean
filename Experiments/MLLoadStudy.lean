import RCompress.Formats.Brotli.Snapshots.Pages.FieldDirectory

namespace Experiments.MLLoadStudy

open RCompress RCompress.Brotli RCompress.Wire RCompress.Brotli.Snapshots
open RCompress.Brotli.Snapshots.Page

def run : IO Unit := do
  IO.println "size,period,mode,bytes,directory,fields,missing"
  for n in [0,1,16,31,64,127,256,513,2048] do
    for p in [1,3,8,16,31,64,128,256] do
      for mode in [0,1,2] do
        let xs := (List.range n).map fun i =>
          if mode == 0 then 0 else if mode == 1 then (i/17)%16 else (i*i*73+13)%256
        let some a := Page.store p xs | throw <| IO.userError "not representable"
        unless a.bytes == Page.price p xs && (Page.store 0 xs).isNone do
          throw <| IO.userError "cost"
        let ref := xs.toArray
        for i in [:n+2] do
          unless a.get i == ref[i]? do throw <| IO.userError "read"
        IO.println s!"{n},{p},{mode},{a.bytes},{a.records.directory.size},{n},2"

end Experiments.MLLoadStudy
