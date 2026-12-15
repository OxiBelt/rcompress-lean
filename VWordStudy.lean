import RCompress.Formats.Container.VarintTree

open RCompress RCompress.Wire Varint.Stream Varint.Stream.BlockTest

def main : IO Unit := do
  IO.println "waiting_bytes,masks,partitions,scalar_steps,batch_bytes,extra_bytes,max_extra,accept,need,reject"
  for k in [0:9] do
    let mut steps := 0
    let mut touched := 0
    let mut maxExtra := 0
    let mut cuts := 0
    let mut accept := 0
    let mut need := 0
    let mut reject := 0
    for n in [0:512] do
      let a := prefixBytes k n
      let q := Word.save a
      let xs := packet n
      let answer := Word.scanner.feed (.need q) xs
      unless Word.admissible q && Word.batch q xs == answer do throw <| IO.userError "complete"
      for i in [0:xs.length+1] do
        let ys := xs.take i
        let one := Word.batch q ys
        let scalar := used q ys
        let lanes := inspected q ys
        unless one == Word.scanner.feed (.need q) ys && cut q xs i == answer &&
            scalar ≤ lanes && lanes ≤ 9-k && scalar+one.2.length == i do
          throw <| IO.userError s!"prefix {k}, mask {n}, cut {i}"
        match one.1 with
        | .accept _ => accept := accept+1
        | .need _ => need := need+1
        | .reject => reject := reject+1
        steps := steps+scalar
        touched := touched+lanes
        maxExtra := max maxExtra (lanes-scalar)
        cuts := cuts+1
    IO.println s!"{k},512,{cuts},{steps},{touched},{touched-steps},{maxExtra},{accept},{need},{reject}"
