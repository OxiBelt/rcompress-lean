import RCompress.Prefix.Counters
import RCompress.Formats.Deflate.Fixed

namespace RCompress.PrefixCode
open Wire

def fixedWidths : List Nat := (List.range 288).map Deflate.symbolWidth

set_option maxRecDepth 8192 in
theorem fixed_fits : Fits fixedWidths 9 := by decide +kernel

set_option maxHeartbeats 4000000 in
set_option maxRecDepth 8192 in
theorem fixed_agree :
    fastEntries .shorterFirst fixedWidths 9 =
      (List.range 288).map (fun x => (x, Deflate.fixedWord x)) := by decide +kernel

theorem fixed_shape {x : Nat} {bs : Bits} :
    Shape .shorterFirst fixedWidths x bs ↔ Deflate.FixedSymbol x bs := by
  rw [← fast_shape _ fixed_fits,fixed_agree,Deflate.fixed_encoding]
  simp [eq_comm]
  grind

theorem example_longer_first :
    fastEntries .longerFirst [1,2,3,0,4,4] 4 =
      [(0,[true]),(1,[false,true]),(2,[false,false,true]),
       (4,[false,false,false,false]),(5,[false,false,false,true])] := by decide +kernel

end RCompress.PrefixCode
