import RCompress.Pipeline.SealedSpec
import RCompress.Formats.Gzip.Member
import RCompress.Formats.Zlib

namespace RCompress.Envelope
open Wire

def adlerStep (s : Adler.Pair) (xs : Bytes) :=
  Adler.grouped false (Adler.reduce s) xs

theorem reduced (s : Adler.Pair) (xs : Bytes) :
    Adler.reduce (adlerStep s xs) = adlerStep s xs := by
  rw [adlerStep,Adler.grouped_eq,← Adler.defer]
  simp [Adler.reduce]

def adler : Seal Adler.Pair where
  init := Adler.start
  update := adlerStep
  trailer s := big 4 (Adler.value s)
  append s xs ys := by
    conv => rhs;rw [adlerStep,Adler.grouped_eq]
    rw [reduced]
    simp only [adlerStep,Adler.grouped_eq,Adler.run_append]
  size _ := by simp

theorem adler_eq (xs : Bytes) :
    adler.trailer (adler.update adler.init xs) = big 4 (Adler.digest xs) := by
  change big 4 (Adler.value (adlerStep Adler.start xs)) = _
  rw [adlerStep,Adler.grouped_eq];rfl

theorem adler_bound (s : Adler.Pair) (xs : Bytes) :
    (adler.update s xs).a < 65521 ∧ (adler.update s xs).b < 65521 := by
  change (adlerStep _ _).a < _ ∧ (adlerStep _ _).b < _
  rw [← reduced]
  exact ⟨Nat.mod_lt _ (by decide),Nat.mod_lt _ (by decide)⟩

abbrev SumSize := CRC.Word × BitVec 32

def crc : Seal SumSize where
  init := (CRC.init,0)
  update s xs := (CRC.sliced s.1 xs,s.2 + BitVec.ofNat 32 xs.length)
  trailer s := little 4 (s.1 ^^^ CRC.init).toNat ++ little 4 s.2.toNat
  append s xs ys := by
    simp only [CRC.sliced_eq,CRC.append,List.length_append,BitVec.ofNat_add,BitVec.add_assoc]
  size _ := by simp

theorem crc_eq (xs : Bytes) :
    crc.trailer (crc.update crc.init xs) =
      little 4 (CRC.digest xs) ++ little 4 (Gzip.isize xs) := by
  simp [crc,CRC.sliced_eq,CRC.digest,Gzip.isize,BitVec.toNat_ofNat]

end RCompress.Envelope
