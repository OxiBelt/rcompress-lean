import RCompress.Formats.Deflate.Coupled.NibbleGate

open RCompress Deflate.Coupled.Nibble Deflate.Coupled.Nibble.Probe

def main : IO Unit := do
  IO.println "origin,length,matching,truncated,one_bit_changes,hits,identical_guess"
  for a in List.finRange 242 do
    let h := Packed.direct a
    let rest := [5,4,3,2,1]
    let mut hits := 0
    let mut same := 0
    for m in [Mode.all,.two,.biased] do
      unless gate m (h++rest) == some (a,rest) do throw <| IO.userError "hit"
    for i in [:h.length] do
      unless (gate .two (h.take i)).isNone do throw <| IO.userError "short"
      for b in [:8] do
        let changed := h.modify i (fun u => u ^^^ UInt8.ofNat (2^b))
        if Mode.two.guess changed == a.val then same := same+1
        let g := gate .two changed
        unless g == gate .all changed && g == gate .biased changed do
          throw <| IO.userError "mismatch"
        if let some (t,bs) := g then
          unless Packed.direct t ++ bs == changed && t != a do throw <| IO.userError "prefix"
          hits := hits+1
    IO.println s!"{a.val},{h.length},3,{h.length},{h.length*8},{hits},{same}"
