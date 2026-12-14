import RCompress.Experiments.TradeRange

open RCompress Brotli Resize Retention

namespace BTradeStudy

/-- Enumerate suffixes explicitly for each window, then perform an
    independent pairwise dominance check over the surviving minima. -/
def oracle (xs : List Site) (old d cap : Nat) :=
  let possible := (List.range (cap-9)).filterMap fun j =>
    let q := 10+j
    let best := (List.range (d+1)).find? fun k =>
      xs.all fun s => decide (address d (size old) s = address k (size q) s)
    best.map fun k => (q,k)
  possible.filter fun c =>
    !(possible.any fun t => t != c && t.1 ≤ c.1 && t.2 ≤ c.2)

def sample (a d : Nat) : Array Site :=
  #[⟨0,1⟩,⟨1,1⟩,⟨1007,1008⟩,⟨1009,1009⟩,⟨a,a⟩,⟨a+1,a+1⟩,
    ⟨a+1,a+d⟩,⟨a+1,a+d+1⟩,⟨a+100,a+d+2⟩,⟨a+1023,a+d+1⟩,
    ⟨a+1024,a+d+1⟩,⟨a+1025,a+d+1⟩,⟨a+2048,a+d+2⟩,
    ⟨a+4096,a+d+1⟩,⟨a+6000,a+1⟩]

def row (i d cap : Nat) : IO Unit := do
  let sites := sample (size i) d
  let mut freq := Array.replicate 6 0
  let mut over := 0
  let mut checked := 0
  for x in sites do
    for y in sites do
      let ss := [x,y]
      let got := choices ss i d cap
      unless got == oracle ss i d cap do throw <| IO.userError s!"frontier {repr ss}"
      freq := freq.modify got.length (·+1)
      let mut prev := none
      for (b,k) in got do
        checked := checked+1
        if let some (last,suffix) := prev then
          unless b == last+1 && k < suffix do throw <| IO.userError "gap"
        if size i + d < size b + k then over := over+1
        prev := some (b,k)
  IO.println s!"{i},{d},{cap},{freq[0]!},{freq[1]!},{freq[2]!},{freq[3]!},{freq[4]!},{freq[5]!},{checked},{over}"
  (← IO.getStdout).flush

end BTradeStudy

def main : IO Unit := do
  IO.println "old,suffix,cap,none,one,two,three,four,five,points,overshoot"
  for old in [10,11,12] do
    for dict in [0,16,1023,1024,1025,2048,3072,4100] do
      for cap in [10,11,14] do
        BTradeStudy.row old dict cap
