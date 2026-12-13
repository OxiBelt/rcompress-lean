import RCompress.Checksum.EndpointRead
import RCompress.Algorithms.AdlerInterior
import RCompress.Algorithms.CRCTableInterior

namespace RCompress.LZ

def reflected : Restore CRC.Word := ⟨4,CRC.viaBytes⟩
def paired : Restore Adler.Pair := ⟨2,fun _ _ => Adler.inner⟩

theorem reflected_ok (seed : CRC.Word) : reflected.Valid (CRC.run seed) := by
  intro h xs r _ lt small
  rw [CRC.append,CRC.append]
  exact CRC.viaBytes_ok _ _ small (Nat.le_of_lt lt)

theorem paired_ok : paired.Valid (Adler.run Adler.start) := by
  intro h xs r pos lt small
  change xs.length ≤ 2 at small
  have len : xs.length = 2 := by omega
  have one : r = 1 := by omega
  rcases xs with _|⟨a, _|⟨b,xs⟩⟩
  · simp at len
  · simp at len
  have z : xs = [] := by simpa using len
  subst xs
  rw [one,Adler.run_append,Adler.run_append]
  exact Adler.inner_eq _ a b (Adler.reduced _)

theorem strict {α : Type} {f : Bytes → α} {w : Restore α}
    (ok : w.Valid f) {x y : Bytes} (len : x.length = y.length) (pos : 1 < x.length)
    (eq : f x = f y) (diff : f (x.take 1) ≠ f (y.take 1)) : w.width < x.length := by
  apply Nat.lt_of_not_ge
  intro le
  have a := ok [] x 1 (by decide) pos le
  have b := ok [] y 1 (by decide) (by rwa [← len]) (by rwa [← len])
  simp only [List.nil_append,len,eq] at a b
  exact diff (a.symm.trans b)

theorem crcWidth {w : Restore CRC.Word} (ok : w.Valid (CRC.run CRC.init)) : w.width ≤ 4 := by
  have le := strict ok (x := [0,0,0,0,0]) (y := [1,150,48,7,119])
    rfl (by decide) (by decide +kernel) (by decide +kernel)
  exact Nat.le_of_lt_succ le

theorem adlerWidth {w : Restore Adler.Pair} (ok : w.Valid (Adler.run Adler.start)) :
    w.width ≤ 2 := by
  have le := strict ok (x := [0,2,0]) (y := [1,0,1])
    rfl (by decide) (by decide +kernel) (by decide +kernel)
  exact Nat.le_of_lt_succ le

end RCompress.LZ
