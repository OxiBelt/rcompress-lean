import RCompress.Algorithms.Waves.RelativeWitness

open RCompress RCompress.LZ.Wave LZ.Wave.Local

def main : IO Unit := do
  IO.println "width,stage,broken_chain,age,first_distance,next_distance,earliest,issued"
  for w in [3,4,5,7,8,9,13,15,16,17,31,32,33,63,64,65,127,128,129,257] do
    for j in [:8] do
      if 2*2^j ≥ w then continue
      for cut in [false,true] do
        let xs := Age.input w (2^j) cut
        let result := execute [65] xs
        let actual := materialize [65] xs (j+1)
        let first := distance xs w j w
        let jump := distance xs w (j+1) w
        let start := earliest xs ⟨w,j+1⟩ w
        unless result == some (List.replicate w 65) && first == horizon w j &&
            jump == (if cut then w else w-1) && start == (if cut then 0 else 1) &&
            actual.isSome == cut && uses w j first do throw <| IO.userError "useful age"
        IO.println s!"{w},{j},{cut},{horizon w j},{first},{jump},{start},{actual.isSome}"
