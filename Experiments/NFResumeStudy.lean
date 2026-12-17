import RCompress.Algorithms.Checkpoint.CompactRestore

namespace Experiments.NFResumeStudy

open RCompress RCompress.LZ RCompress.LZ.Checkpoint

def run : IO Unit := do
  IO.println "window,prior,blocks,layouts,keys,baseSlots,peakSlots,peakPositions"
  for w in [0,1,2,4,8,16,32,64,256,4096] do
    let p := Limits.mk w 3 258
    for n in ([0,1,w/2,w-1,w,w+1,2*w+7] : List Nat).eraseDups do
      let a := (List.range n).toArray.map (fun i => (3*i+i/83+1).toUInt8)
      let mut attempts := 0
      let mut admitted := 0
      let mut keys := 0
      let mut slots := 0
      let mut maxBase := 0
      let mut maxKey := 0
      for d in [0,1,2,3,4,8,16,64,w,w+1] do
        let ts := if d == 0 then [Token.lit 88] else [Token.copy d 3,Token.copy 1 5]
        for k in [0,3,8,16] do
          for r in [0,w/2,w] do
            attempts := attempts+1
            if let .ok s := survey p n k ts then
              let l := arrange n r s ts
              let ys := l.save a
              let g := l.openKey ys
              unless ys.length ≤ min l.extent (max r k) && l.extent ≤ min w n &&
                  g.length == l.extent && observe p r a.toList ts == observe p r g ts do
                throw <| IO.userError "layout bounds"
              admitted := admitted+1
              keys := keys+ys.length
              slots := slots+g.length
              maxBase := max maxBase g.length
              maxKey := max maxKey ys.length
      IO.println s!"{w},{n},{attempts},{admitted},{keys},{slots},{maxBase},{maxKey}"

end Experiments.NFResumeStudy
