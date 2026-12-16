import RCompress.Formats.Deflate.Coupled.MenuCapacity

open RCompress Deflate Deflate.Coupled Deflate.Coupled.Band

def main : IO Unit := do
  IO.println "removed,entries,covered,upper,missed"
  let all := coverage menu
  unless all == 80 do throw <| IO.userError "complete"
  for i in [:menu.length] do
    let left := menu.eraseIdx i
    let c := coverage left
    unless c ≤ 15*left.length && c < all do throw <| IO.userError "bound"
    IO.println s!"{i},{left.length},{c},{15*left.length},{all-c}"
