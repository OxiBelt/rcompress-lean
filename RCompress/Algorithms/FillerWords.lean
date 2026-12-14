import RCompress.Formats.Deflate.FillerBook
import RCompress.Pipeline.WriterFold

namespace RCompress.Deflate.Splice.Filler
open Wire

def firstWord (v : Hint) (e : Delta) :=
  let base := if e.val = 0 then 0xac00000d030004
              else if e.val = 1 then 0xec000009830004 else 0xe400000d850004
  base + 8*v.val

def reverseEnd (v : Hint) :=
  let x := 15-v.val
  8*(x%2) + 4*(x/2%2) + 2*(x/4%2) + x/8

def secondWord (v : Hint) (e : Delta) :=
  let shift := e.val
  let count := 102+v.val
  let tail :=
    if shift = 0 then 0x7a + 256*count + 32768*0x3927
    else if shift = 1 then 0x3f5 + 1024*count + 131072*0x1923
    else
      let last := 0x311 + 4*(5-shift) + 64*(8-max 5 shift)
      0x3f5 + 1024*count + 2^(19+shift)*last
  tail + 2^(30+shift)*reverseEnd v

def left (v : Hint) (e : Delta) := Reservoir.mk (firstWord v e) 56
def right (v : Hint) (e : Delta) := Reservoir.mk (secondWord v e) (34+e.val)

theorem firstFit : ∀ v e, firstWord v e < 2^56 := by decide +kernel
theorem secondFit : ∀ v e, secondWord v e < 2^(34+e.val) := by decide +kernel
theorem digit : ∀ v, reverseEnd v = value (high 4 (15-v.val)) := by decide +kernel

theorem same : ∀ v e, (left v e).bits ++ (right v e).bits = (block v e).bits 0 false :=
  by decide +kernel

end RCompress.Deflate.Splice.Filler
