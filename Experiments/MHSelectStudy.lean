import RCompress.Formats.Brotli.Builtin
import RCompress.Formats.Shared.Masks.ActivationRule

namespace Experiments.MHSelectStudy

open RCompress RCompress.Shared RCompress.Shared.Masks
open RCompress.Brotli Brotli.Segment Brotli.Segment.Tile

open RCompress.Shared.Masks.Inspect

def run : IO Unit := do
  let some s := Brotli.standard | throw <| IO.userError "standard"
  IO.println "names,length,bindings,minSaved,maxSaved,charge,grouped,worstDirect,worstGrouped,predicted"
  for names in [1,4,16,64] do
    for n in [0,1,7,255] do
      let ts := Array.replicate n (Transform.mk [] (.first .ferment) [])
      let l : Masks.Library := ⟨s,#[],Array.replicate names ts⟩
      for count in [1,8,64] do
        let bs := (List.range count).map fun i => Binding.mk 0 (UInt8.ofNat (i%names))
        let used := Inspect.marks l bs
        let lo := forecast l bs used (low l)
        let hi := forecast l bs used (high l)
        for tax in [0,1,names+count,2*names+3*count,(lo+hi)/2,hi,hi+1] do
          let method := Inspect.select l bs used tax
          let mut a := 0
          let mut b := 0
          for x in [lo:hi+1] do
            let d := count+x
            let g := count+tax
            a := max a (d-min d g)
            b := max b (g-min d g)
          let p := worst lo hi tax method
          let policy : Policy := fun i _ => i+3
          unless a == worst lo hi tax .direct && b == worst lo hi tax .grouped &&
              p == min a b && Inspect.dispatch policy tax l bs == filtered policy l bs do
            throw <| IO.userError "regret"
          IO.println s!"{names},{n},{count},{lo},{hi},{tax},{method == .grouped},{a},{b},{p}"

end Experiments.MHSelectStudy
