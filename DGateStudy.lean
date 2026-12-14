import RCompress.Formats.Deflate.AliasGate
import RCompress.Experiments.TrainPatterns

open RCompress Wire LZ Deflate Deflate.Variant

namespace DGateStudy
open Race

/-- Reference comparing realized costs directly. -/
def brute (p : Race.Price) (x y : Nat) :=
  let cost := min (p.normal+x) (p.merged+y)
  if octets cost == octets (p.strict+x) then Path.strict
  else if cost == p.normal+x then Path.normal else Path.merged

def trial (extra : Nat) : IO Unit := do
  let mut n := 0
  let mut aFirst := 0
  let mut bFirst := 0
  let mut early := 0
  let mut keep := 0
  for ordinary in [:17] do
    for alt in [:17] do
      let p := Price.mk (ordinary+extra) ordinary alt
      for a in [83:86] do
        for b in [83:86] do
          let xs := List.range' a 5
          let ys := List.range' b 5
          for x in xs do
            for y in ys do
              let ref := brute p x y
              let f := (Race.order p a b false x y)
              let s := (Race.order p a b true x y)
              let optimal := budget p a b x y
              let left := ys.all (fun v => brute p x v != .merged)
              let right := xs.all (fun u => brute p u y == .merged)
              unless ref == f.1 && ref == s.1 && (f.2 == 1) == left && (s.2 == 1) == right &&
                  optimal == min f.2 s.2 && (optimal == 1) == (left || right) do
                throw <| IO.userError "certificate"
              n := n+1
              aFirst := aFirst+f.2
              bFirst := bFirst+s.2
              early := early+optimal
              keep := keep+(ref == .strict).toNat
  IO.println s!"{extra},{n},{aFirst},{bFirst},{early},{keep}"

def check (name : String) (ts : List Token) : IO Unit := do
  let r := Dual.task ts 83 83
  let bytes := Dual.produce ts r
  let raw := Dual.encode ts
  let x := (Dual.header ts false).length
  let y := (Dual.header ts true).length
  let p := Dual.rates ts
  let f := queries p 83 83 false x y
  let s := queries p 83 83 true x y
  unless bytes == raw && r.path == brute p x y && r.calls == min f s do
    throw <| IO.userError "wire"
  IO.println s!"{name},{count258 ts},{x},{y},{f},{s},{r.calls},{repr r.path},{bytes.length}"

end DGateStudy

def main (args : List String) : IO Unit := do
  if args.contains "--grid" then
    IO.println "saving,cases,normal_first,merged_first,adaptive,strict"
    for extra in [:9] do DGateStudy.trial extra
    return
  IO.println "input,n258,normal_header,merged_header,normal_first,merged_first,adaptive,path,out"
  for (name,ts) in Dual.Examples.grid do
    if !args.contains "--quick" || ["none-0","none-1","tail-1","tail-64","flat-80"].contains name then
      DGateStudy.check name ts
