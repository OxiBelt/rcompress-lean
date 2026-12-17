import RCompress.Formats.Brotli.Segmentation.FermentCensus

namespace RCompress.Brotli.Segment

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
theorem shiftLayers :
    (List.range 17).map (observation 4) =
      [(1,1),(4,5),(13,18),(36,54),(90,122),(134,175),
       (168,207),(193,226),(211,234),(222,236),(229,236),(232,236),
       (233,236),(233,236),(233,236),(233,236),(233,236)] ∧
    verifies 4 9 12 ∧ (algebra 4).length = 236 ∧
    (∀ i : Fin 4, (saturated 4 i.val).length = 233) := by
  decide +kernel

set_option maxRecDepth 6000 in
set_option maxHeartbeats 1200000 in
theorem shiftPeak :
    (catalogue 4 8).length = 234 ∧ (catalogue 4 9).length = 236 ∧
      (states 4 11).length = 232 ∧ (states 4 12).length = 233 := by decide +kernel

end RCompress.Brotli.Segment
