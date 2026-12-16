import RCompress.Formats.Deflate.Learned.SkylineSplit

open RCompress Deflate Deflate.Learned Deflate.Learned.Skyline

def main : IO Unit := do
  IO.println "width,slots,partitions,checks,kept"
  for w in [1,2,4,8,16,64,256,1024,8194,16385] do
    let b := Extreme.book
    let bank := Bank.build b w (Skyline.choices w)
    let test (xs : List (Option Nat)) :=
      xs.foldl (fun u d => Network.join u (Network.leaf b w d)) (Network.leaf b w none)
    let ds := bank.toList
    let active := Bank.compact bank
    let mut cases := 0
    for n in [:ds.length+1] do
      let r := Network.join (test (ds.take n)) (test (ds.drop n))
      for low in [0,2,w] do
        for high in [1,5,28,29] do
          unless r.limits == summary b w active && r.emit low high == scan b w active low high do
            throw <| IO.userError "parallel"
          cases := cases+1
    IO.println s!"{w},{ds.length},{ds.length+1},{cases},{(test ds |>.emit 0 29).length}"
