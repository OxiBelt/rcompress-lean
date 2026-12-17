import RCompress.Formats.Brotli.Reference.WideVectors
import RCompress.Formats.Brotli.Segmentation.SnapshotGap
import RCompress.Formats.Shared.Search.AttainSearch
import RCompress.Formats.Shared.Masks.FrameDecoder

namespace Experiments.MHFrameStudy

open RCompress RCompress.Shared RCompress.Shared.Masks
open RCompress.Brotli Brotli.Segment Brotli.Segment.Tile

def makeFile (k : Nat) (prior : Bytes) : Shared.File :=
  let bs : List Binding := [⟨0,0⟩,⟨1,1⟩,⟨0,1⟩,⟨1,0⟩,⟨0,0⟩]
  let ctx := some ((List.range 64).map (fun i => UInt8.ofNat ((k+i)%bs.length)))
  ⟨prior,[Tile.Bank.Gap.raw],[Search.Length.Saturated.bank],bs,ctx⟩

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "standard"
  IO.println "first,prefix,plan,fileBytes,checks,accepted,tight"
  let plans : List Plan := [cover (fun i _ => 2*i+1),fun _ _ => [],
    fun _ _ => [⟨1,7⟩,⟨99,3⟩,⟨1,4⟩]]
  for first in [:5] do
    for extra in [[],[1,2,3,4,5]] do
      let f := makeFile first extra
      let raw := f.put
      let some file := Shared.File.read false raw | throw <| IO.userError "read"
      let src := file.compile s
      let some order := src.order 0 | throw <| IO.userError "order"
      for (plan,t) in plans.zipIdx do
        let some obj := loadFile .flat plan s false raw | throw <| IO.userError "load"
        if (loadFile .flat plan s false raw.dropLast).isSome then throw <| IO.userError "short"
        let mut checks := 0
        let mut accepted := 0
        let mut tight := 0
        for n in [4,7,24] do
          let mut offset := 0
          for d in order do
            for id in [offset,offset+1,offset+d.capacity n-1,offset+d.capacity n] do
              let word := Brotli.lookup n order id
              let size := (word.getD [1,2,3,4]).length
              if size == 0 then continue
              let packet := Brotli.Singleton.encode f n id size
              let ans := obj.inflate s.context true size packet
              unless ans == Shared.inflate s file size packet && ans == word do
                throw <| IO.userError "result"
              if ans.isSome then accepted := accepted+1
              unless (obj.inflate s.context true (size-1) packet).isNone do
                throw <| IO.userError "limit"
              tight := tight+1
              checks := checks+1
            offset := offset+d.capacity n
        IO.println s!"{first},{extra.length},{t},{raw.length},{checks},{accepted},{tight}"

end Experiments.MHFrameStudy
