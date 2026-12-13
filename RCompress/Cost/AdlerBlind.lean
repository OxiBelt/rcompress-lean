import RCompress.Cost.PairBlind
import RCompress.Checksum.Adler

namespace RCompress.LZ.Cuts

def sum := Adler.run Adler.start

theorem sums (m : Missing) : ¬Enough sum m := by
  cases m with
  | before =>
    apply blind (a := replace 4 [0,2,0]) (b := replace 4 [1,0,1]) <;> decide +kernel
  | after =>
    apply blind (a := zeros) (b := replace 14 [1]) <;> decide +kernel
  | residual =>
    apply blind (a := replace 9 [0,2,0]) (b := replace 9 [1,0,1]) <;> decide +kernel

end RCompress.LZ.Cuts
