import RCompress.Formats.Brotli.Reference.WideVectors
import RCompress.Formats.Shared.Masks.MaskCampaign
import RCompress.Formats.Brotli.Snapshots.PaletteStream

namespace Experiments.MKDecodeStudy

open RCompress Brotli Brotli.Segment Brotli.Snapshots

open RCompress.Brotli.Snapshots.Palette

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "standard"
  IO.println "profile,mode,slots,checks,accepted,tight,truncated,altered"
  for (f,profile) in [Brotli.Singleton.emptyFile,Shared.Search.Length.Saturated.file,
      Shared.Masks.Repeated.file].zipIdx do
    let d := if profile == 0 then s.dict else Shared.Search.Length.Saturated.dict s
    let src := f.compile s
    let ext := profile != 0
    for (method,j) in Palette.forms.zipIdx do
      for cap in [0,16] do
        let plan := Palette.builder .compact 4 (fun _ => method)
        let installed := Palette.install plan cap src
        let mut correct := 0
        let mut tight := 0
        let mut altered := 0
        let mut cut := 0
        for n in [4,7,12,24] do
          let k := population d.words.depths n
          for id in [0,1,14,15,16,k-1,k,9*k+7,d.capacity n-1] do
            let some out := d.get n id | throw <| IO.userError "entry"
            if out.isEmpty then continue
            let offset := if profile == 2 then 63*d.capacity n else 0
            let input := Brotli.Singleton.encode f n (id+offset) out.length
            let changed := input.modify (input.length/2) (· ^^^ 1)
            let z := out.length
            for ((budget,v),i) in [(z,input),(z-1,input),(z,input.dropLast),(z,changed)].zipIdx do
              let a := installed.inflate s.context ext budget v
              unless a == Brotli.decode s.context src ext budget v do
                throw <| IO.userError "decoder"
              match i with
              | 0 =>
                unless a == some out do throw <| IO.userError "expected"
                correct := correct+1
              | 1 =>
                unless a.isNone do throw <| IO.userError "budget"
                tight := tight+1
              | 2 => if a.isSome then cut := cut+1
              | _ => if a.isSome then altered := altered+1
        IO.println s!"{profile},{j},{cap},{4*correct},{correct},{tight},{cut},{altered}"

end Experiments.MKDecodeStudy
