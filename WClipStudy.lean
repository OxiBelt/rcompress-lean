import RCompress.Algorithms.Waves.ShortcutIndices

open RCompress RCompress.LZ LZ.Wave

namespace WClipStudy

def test (r n : Nat) : IO Unit := do
  let mut same := 0
  let mut raw := 0
  let mut fronts := 0
  let mut pairs := 0
  let w := 2^r
  let h := (List.range 128).map UInt8.ofNat
  for k in [:24] do
    let xs := (List.range n).map fun i =>
      if (i+k)%7 == 0 then Op.byte (UInt8.ofNat i) else .back ((i*257+k*k*51)%128+1)
    let ys := xs.map (Shortcut.clip w)
    let menu := Profile.menu r
    let some old := execute h xs | throw <| IO.userError "old"
    let some fresh := execute h ys | throw <| IO.userError "new"
    if old == fresh then same := same+1
    raw := raw+(xs.zip ys).countP (fun p => p.1 != p.2)
    for g in [Profile.total,Profile.depth] do
      let a := Local.frontier g menu xs
      let b := Local.frontier g menu ys
      unless a.map (fun x => (x.price,x.tasks)) == b.map (fun x => (x.price,x.tasks)) do
        throw <| IO.userError "plan"
      for z in b do
        unless perform menu h xs z.tasks == some old do throw <| IO.userError "address"
      fronts := fronts+a.length
    let q := Local.after w r menu xs
    let z := Local.after w r menu ys
    unless q.sizes == z.sizes do throw <| IO.userError "reach"
    pairs := pairs+1
  IO.println s!"{w},{n},{pairs},{raw},{same},{pairs-same},{fronts}"

end WClipStudy

def main : IO Unit := do
  IO.println "width,length,programs,changed_operands,bytes_equal,bytes_different,prices"
  for r in [:7] do
    for n in [1,4,12,31,64] do WClipStudy.test r n
