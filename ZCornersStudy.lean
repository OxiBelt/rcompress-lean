import RCompress.Formats.Zstd.Joint.PriceMaxima

open RCompress LZ Wave Zstd Zstd.Joined Stored Compact

namespace ZCornersStudy

def possible (i l c p : Nat) := if c == 0 then l == i && p == i
  else decide (l+3*c ≤ i ∧ p < l)

def shape (u : Bool) (i : Nat) (x y : Box.Ledger) :=
  (List.range (i+1)).all fun l => (List.range (i/3+1)).all fun c =>
    (List.range (i+1)).all fun p => !possible i l c p ||
      decide ((Box.eval u x l c p).le (Box.eval u y l c p))

end ZCornersStudy

def main : IO Unit := do
  IO.println "case,position,pairs,accepted,status_misses,price_misses,outside,shape_gains"
  let cases : List Bytes := [List.replicate 9 0,
    (List.range 12).map (fun i => UInt8.ofNat (i%3)),
    (List.range 13).map (fun i => UInt8.ofNat ((i+i/4)%2))]
  for (v,id) in cases.zipIdx do
    let r : Joined.Request := ⟨v,13,3,4,24⟩
    let n := v.length
    let u := Alphabet.single v
    let tab := (Compact.selector r).build (n+1) (n+1)
    for i in [:n+1] do
      let xs := (tab.read [] (i+1)).take 10
      let mut ok := 0
      let mut status := 0
      let mut lost := 0
      let mut outside := 0
      let mut gain := 0
      for x in xs.map Joint.Row.code do
        for y in xs.map Joint.Row.code do
          let test := Box.check u i x y
          unless test == Box.brute u i x y do throw <| IO.userError "test"
          if x.state.late.done != y.state.late.done then status := status+1
          else if test then ok := ok+1
          else
            let k := Box.corner u i x y
            let l := k.lit.pos
            let c := k.seq.pos
            let p := k.run.pos
            unless l ≤ i && c ≤ i/3 && p ≤ i &&
                !(decide ((Box.eval u x l c p).le (Box.eval u y l c p))) do
              throw <| IO.userError "witness"
            lost := lost+1
            if !ZCornersStudy.possible i l c p then outside := outside+1
            if ZCornersStudy.shape u i x y then gain := gain+1
      IO.println s!"{id},{i},{xs.length^2},{ok},{status},{lost},{outside},{gain}"
