import RCompress.Formats.Brotli.Scalars.ModularComposition

open RCompress Brotli Brotli.Scalars

def main : IO Unit := do
  IO.println "case,all,bytes,compositions,naive16bitMisses,collisions"
  let words : List Bytes := [[],[128],[127,0,65],[192,49,224,128,65],[239,255,192,1],
    [240,48,69,240],[247,0,1,255,240,11,22,33],[97,98,240,97,98,99]]
  let params : List Parameter := [0,1,63,64,127,128,2047,2048,32767,32768,32769,65535]
  for (xs,i) in words.zipIdx do
    for every in [false,true] do
      let mut wrong := 0
      let mut collisions := 0
      for p in params do
        for q in params do
          let a := displacement p
          let b := displacement q
          let first := applyShift every a xs
          let composed := applyShift every b first
          let wrapped : Parameter := ⟨(p.val+q.val)%65536,Nat.mod_lt _ (by decide)⟩
          unless composed == applyShift every (a+b) xs do throw <| IO.userError "composition"
          if composed != applyShift every (displacement wrapped) xs then wrong := wrong+1
          if first == applyShift every b xs then collisions := collisions+1
      IO.println s!"{i},{every},{xs.length},{params.length^2},{wrong},{collisions}"
