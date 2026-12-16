import RCompress.Formats.Zstd.Reverse.RepeatRecord

open RCompress Zstd Backward

def main : IO Unit := do
  IO.println "type,controls,unique,max_value,bits"
  let elements := none :: [1,2,3,4,7,8,255,256,65535,65536,131070,131071].map some
  for (link,id) in ([.same,.firstPair,.lastPair,.minus] : List Link).zipIdx do
    let mut keys := []
    let mut top := 0
    for x in elements do
      for y in elements do
        for z in elements do
          let p : Packed := some (⟨x,y,z⟩,link)
          let b := Record.encode p
          unless b.toNat != 0 && Record.decode b == Backward.pack p &&
              expand (Record.decode b) == expand p do throw <| IO.userError "decode"
          keys := b::keys
          top := max top b.toNat
    IO.println s!"{id},{keys.length},{keys.eraseDups.length},{top},{top.log2+1}"
  unless Record.encode none == 0 && (Record.decode 0).isNone do
    throw <| IO.userError "bottom"
