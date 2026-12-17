import RCompress.Formats.Shared.Search.WordDriven

namespace Experiments.LWForwardStudy

open RCompress Brotli Brotli.Scalars Shared Shared.Search

def run : IO Unit := do
  IO.println "words,transforms,family,queries,successes,products,probes,occupied"
  for n in [0,1,2,7,16,32] do
    let bank : Bank := ⟨n,fun i =>
      [UInt8.ofNat (97+i%5),192,0,240,65,128,UInt8.ofNat (i%11),225]⟩
    for t in [1,17,255] do
      let rs := (consecutive t).reverse
      let tab := ranks rs
      let kinds : List Family :=
        [.fixed .identity,.fixed (.omitLast 1),.fixed (.all .ferment),.moving false,.moving true]
      for (f,j) in kinds.zipIdx do
        let mut hits := 0
        for i in [:12] do
          let ys := (f.op ⟨i*23%65536,Nat.mod_lt _ (by decide)⟩).run (bank.word i)
          for y in [ys,ys.reverse] do
            let a := byWord bank f tab y
            unless a == product bank f rs y do throw <| IO.userError "product"
            if a.isSome then hits := hits+1
        IO.println s!"{n},{t},{j},24,{hits},{24*n*t},{24*n},{tab.size}"

end Experiments.LWForwardStudy
