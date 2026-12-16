import RCompress.Formats.Zstd.Joint.PriceMaxima
import RCompress.Formats.Zstd.Joint.PriceDominance

open RCompress LZ Wave Zstd Zstd.Joined Stored Compact

def main : IO Unit := do
  IO.println "case,source,width,pairs,dominates,literals,copies,unequal"
  let data : List Bytes := [List.replicate 9 1,(List.range 12).map (fun i => UInt8.ofNat (i%3)),
    (List.range 14).map (fun i => UInt8.ofNat ((i+i/5)%2))]
  for (v,id) in data.zipIdx do
    for w in [4,8] do
      let r : Joined.Request := ⟨v,13,3,w,24⟩
      let u := Alphabet.single v
      let n := v.length
      let filtered := Compact.selector r
      let tab := filtered.build (n+1) (n+1)
      let mut pairs := 0
      let mut low := 0
      let mut lits := 0
      let mut copies := 0
      let mut changed := 0
      for i in [:n] do
        for t in filtered.edges i do
          let j := i+t.size
          let pool := (tab.read [] (j+1)).take 6
          for x in pool do
            for y in pool do
              pairs := pairs+1
              if !Box.check u j x.code y.code then continue
              let left := Box.extend u t x.code
              let right := Box.extend u t y.code
              unless Box.check u i left right do throw <| IO.userError "dominance"
              low := low+1
              lits := lits+dl t
              copies := copies+ds t
              if x.code.state != y.code.state then changed := changed+1
      IO.println s!"{id},{n},{w},{pairs},{low},{lits},{copies},{changed}"
