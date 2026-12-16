import RCompress.Algorithms.Waves.PreferenceRestore

open RCompress.LZ.Wave Preference Preference.Demo

def main : IO Unit := do
  IO.println "n,modulus,inputs,ticketed,value_only,duplicates"
  for n in [1,2,3,4,8,16,64] do
    let src := sample n 11 7
    let xs := src ++ src ++ src
    for m in [1,4,11,64] do
      let k := key m
      let table := k.tag.bins xs.zipIdx
      let correct := xs.zipIdx.reverse.filter (k.inside table)
      let wrong := xs.reverse.filter (fun x => (Key.read table (k.code x)).any (·.1 == x))
      unless correct == order.tagged.prune xs.zipIdx && wrong.length > correct.length do
        throw <| IO.userError "restoration"
      IO.println s!"{n},{m},{xs.length},{correct.length},{wrong.length},{wrong.length-correct.length}"
