import RCompress.Formats.Brotli.Builtin
import RCompress.Formats.Brotli.Snapshots.MaskTransfers

namespace Experiments.MJTrialsStudy

open RCompress Brotli Brotli.Segment Brotli.Snapshots

open RCompress.Brotli.Snapshots.Ordinal

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "standard"
  let w := s.dict.words
  let extras := #[0,1,32767,32768,65535].map fun k =>
    Transform.mk [64] (.all (.shift k)) [95,64]
  let ts := s.transforms ++ extras
  IO.println "base,words,bytes,regular,shift,successful,oneDecodePerWordLoads,storedFieldBytes"
  for n in [4:25] do
    let words := (List.range (population w.depths n)).map (w.fetch n)
    let data := Ordinal.pack words
    let mut count := 0
    let mut loads := 0
    let mut bytes := 0
    for (xs,i) in words.zipIdx do
      let run := Ordinal.traverse (Ordinal.get weights) n Ordinal.initial (data.fields.get i)
      unless run.1 == some (Snapshots.observe (0,0) xs) do throw <| IO.userError "stored pair"
      loads := loads+run.2
      for t in ts do
        let some got := edit data i xs t | throw <| IO.userError "missing"
        unless got == t.run xs do throw <| IO.userError "transform"
        count := count+1
        bytes := bytes+got.length
    IO.println s!"{n},{words.length},{bytes},{words.length*s.transforms.size},{words.length*extras.size},{count},{loads},{data.fields.bytes.size}"

end Experiments.MJTrialsStudy
