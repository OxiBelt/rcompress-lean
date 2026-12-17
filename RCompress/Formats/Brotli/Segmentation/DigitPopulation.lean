import RCompress.Formats.Brotli.Segmentation.WordCensus

namespace RCompress.Brotli.Segment

namespace Joint

def byLength : List Nat := [1,5,21,79,235,458,817,1295,1821,
  2343,2792,3133,3406,3634,3850,4060,4264,4457,
  4622,4760,4858,4925,4966,4987,4996,4997,4997,
  4997,4997,4997,4997,4997,4997,4997,4997,4997,
  4997,4997]

def byRadius : List Nat := [1,6,27,106,323,691,1218,1888,2619,
  3300,3882,4362,4727,4977,5127,5205,5240,5253,
  5256]

/- Kernel check of the full numerical certificate. Every bit moved
    by the recurrence already has an independent semantic meaning. -/
set_option maxRecDepth 30000 in
set_option maxHeartbeats 6000000 in
set_option exponentiation.threshold 9000 in
theorem check :
    (List.range 38).map (fun n => pop 13 (front n)) = byLength ∧
    (List.range 19).map (fun n => pop 13 (cumulative n)) = byRadius ∧
    front 37 = front 25 ∧ cumulative 37 = cumulative 18 := by
  decide +kernel

theorem measured :
    (List.range 38).map (fun n => (target n).length) = byLength ∧
    (List.range 19).map (fun n => (union n).length) = byRadius := by
  simpa only [popExact,← layerSize,← seenSize] using And.intro check.1 check.2.1

end Joint

end RCompress.Brotli.Segment
