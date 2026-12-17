import RCompress.Algorithms.Checkpoint.IndexedCheckpoint

namespace Experiments.NFReadStudy

open RCompress RCompress.LZ RCompress.LZ.Checkpoint

def run : IO Unit := do
  IO.println "window,source,reach,keys,values,linearValues,sparseValues,largest"
  for w in [8,64,256,512,4096] do
    for n in [1,w/2,w,w+13] do
      let a := (List.range n).toArray.map (fun i => (41*i+i/131+17).toUInt8)
      let p := Limits.mk w 1 258
      for r in [0,w/4,w/2,w] do
        let mut count := 0
        let mut values := 0
        let mut dense := 0
        let mut peak := 0
        for d in ([1,2,4,8,16,32,w/4,w/2,w] : List Nat).eraseDups do
          if d ≤ min w n then
            for m in [1,3,7,23,258] do
              let ts := [Token.copy d m,Token.lit 51,Token.copy d 3]
              let s := Credit.bill ts
              let xs := readKey a r s ts
              unless xs == key n r ts a.toList && xs == capture a r ts &&
                  observe p r a.toList ts == observe p r (rebuild n r ts xs) ts do
                throw <| IO.userError "array checkpoint"
              count := count+1
              values := values+xs.length
              dense := dense+live n r ts
              peak := max peak xs.length
        IO.println s!"{w},{n},{r},{count},{values},{dense},{values-dense},{peak}"

end Experiments.NFReadStudy
