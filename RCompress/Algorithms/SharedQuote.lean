import RCompress.Algorithms.SharedFees

namespace RCompress.Deflate.Cache
open PrefixCode LZ Training

def fixedBytes (s : Input) := (s.fixed+17)/8

def dynamicBytes (s : Input) :=
  let b := book s
  let body := PM.pathCost s.ll b.literals + PM.pathCost s.dd b.distances + s.extra
  ((header b).length+body+10)/8

def cost (s : Input) := min (fixedBytes s) (dynamicBytes s)

theorem fixed (ts : List Token) :
    fixedBytes (full ts) = (fixedBits ts+7)/8 := by
  rw [Shortest.total,fixedBytes,full]

theorem dynamic {h xs : Bytes} {ts : List Token} (ok : Expands limits h ts xs) :
    dynamicBytes (full ts) = (Training.raw ts).length := by
  rw [Training.raw_size ok,body_price]
  simp only [dynamicBytes,train_eq]
  simp only [full]
  have live := extent_live (low := 257) (left_range ok)
  have used := extent_live (low := 1) (right_range ok)
  rw [histogram_price _ (n := llCount ts) live,histogram_price _ (n := ddCount ts) used]

end RCompress.Deflate.Cache
