import RCompress.Formats.Deflate.Coupled.NibbleInversion

open RCompress Wire Deflate.Coupled.Nibble

def nibbles (u : UInt8) :=
  let bs := octet u
  [value (bs.take 4).reverse,value (bs.drop 4).reverse]

def oracle (a : Window) (k : Nat) (bs : Bytes) : Option (Bytes × Bytes) :=
  let ns := bs.flatMap nibbles
  let i := ns.idxOf 15
  if i = ns.length ∨ k < i then none
  else some ((ns.take i).map (fun j => UInt8.ofNat (a.val+j)),bs.drop (i/2+1))

def main : IO Unit := do
  IO.println "budget,wires,success,one_remaining,exhausted"
  for k in [:5] do
    let mut success := 0
    let mut short := 0
    for i in [:65536] do
      let bs := [UInt8.ofNat i,UInt8.ofNat (i/256)]
      let res := scan 241 k bs
      unless res == oracle 241 k bs do throw <| IO.userError s!"oracle {i},{k}"
      if let some (_,rest) := res then
        success := success+1
        if rest.length == 1 then short := short+1
    IO.println s!"{k},65536,{success},{short},{success-short}"
