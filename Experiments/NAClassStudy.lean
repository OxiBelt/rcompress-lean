import RCompress.Formats.Zlib.Preset.WindowClass

namespace Experiments.NAClassStudy

open RCompress RCompress.LZ RCompress.Zlib RCompress.Zlib.Preset

def run : IO Unit := do
  IO.println "common,case,sharedID,visible,profiles,allow,deny,fullWindows"
  for n in [0,1,15,16,17,255,256,511,512,1024,2048,4095,4096,8192,16384,32767,32768] do
    let last := List.replicate n (99:UInt8)
    let a := [1,2,1] ++ last
    for (d,kind) in [a,[2,0,2]++last,[2,0,1]++last,last].zipIdx do
      let r := Preset.compare a d
      let mut grants := 0
      let mut full := 0
      let mut cases := 0
      for info in [:8] do
        let w := 2^(8+info)
        if r.allows w 5 3 then full := full+1
        for b in [:7] do
          for k in [0,1,2,3,4] do
            let bound := Preset.need w b k
            let check := b < 2 || (r.sameId && retain bound a == retain bound d)
            unless check == r.allows w b k do throw <| IO.userError "threshold"
            if check then grants := grants+1
            cases := cases+1
      IO.println s!"{n},{kind},{r.sameId},{r.equalSlots},{cases},{grants},{cases-grants},{full}"

end Experiments.NAClassStudy
