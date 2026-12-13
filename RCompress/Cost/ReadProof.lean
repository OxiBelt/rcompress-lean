import RCompress.Cost.ReadTwice
import RCompress.Cost.AdlerBlind
import RCompress.Cost.CRCBlind
import RCompress.Algorithms.CRCLadder
import RCompress.Algorithms.AdlerQuick

namespace RCompress.LZ.Cuts

def crcAlt : Missing → Bytes
  | .before => replace 4 five
  | .residual => replace 9 five
  | .after => replace 14 [1]

def original : Bytes := [0,0,0,0,0,2,0,0,0,0,2,0,0,0,0]

def adlerAlt : Missing → Bytes
  | .before => [0,0,0,0,1,0,1,0,0,0,2,0,0,0,0]
  | .residual => [0,0,0,0,0,2,0,0,0,1,0,1,0,0,0]
  | .after => [0,0,0,0,0,2,0,0,0,0,2,0,0,0,1]

theorem crcWitness (m : Missing) : localTest check zeros (crcAlt m) m := by
  cases m <;> unfold localTest <;> decide +kernel

theorem adlerWitness (m : Missing) : localTest sum original (adlerAlt m) m := by
  cases m <;> unfold localTest <;> decide +kernel

theorem needThreeCRC : ¬exactTwo check := lower _ _ crcWitness

theorem needThreeAdler : ¬exactTwo sum := lower _ _ adlerWitness

theorem threeCRC :
    ∃ result : CRC.Word → CRC.Word → CRC.Word → CRC.Word, ∀ h : Bytes, h.length = 15 →
      result (lookup check h 5) (lookup check h 15) (lookup check h 10) = check (goal h) :=
  upper (CRC.shortPreserves CRC.init)

theorem threeAdler :
    ∃ result : Adler.Pair → Adler.Pair → Adler.Pair → Adler.Pair, ∀ h : Bytes, h.length = 15 →
      result (lookup sum h 5) (lookup sum h 15) (lookup sum h 10) = sum (goal h) :=
  upper (Adler.verified false)

end RCompress.LZ.Cuts
