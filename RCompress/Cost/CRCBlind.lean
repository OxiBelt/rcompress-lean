import RCompress.Cost.PairBlind
import RCompress.Checksum.CRC

namespace RCompress.LZ.Cuts

def check := CRC.run CRC.init

def five : Bytes := [1,150,48,7,119]

theorem checks (m : Missing) : ¬Enough check m := by
  cases m with
  | before =>
    apply blind (a := zeros) (b := replace 4 five) <;> decide +kernel
  | after =>
    apply blind (a := zeros) (b := replace 14 [1]) <;> decide +kernel
  | residual =>
    apply blind (a := zeros) (b := replace 9 five) <;> decide +kernel

end RCompress.LZ.Cuts
