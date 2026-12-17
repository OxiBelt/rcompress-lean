import RCompress.Formats.Zlib.Preset.FiniteBasis

namespace RCompress.Zlib.Preset
open Wire LZ

namespace Signature

def cutoff (i : Fin 11) :=
  if i.val < 2 then 0 else if i.val = 2 then 16 else 2^(i.val+5)

def examplePair (i : Fin 11) : Bytes × Bytes :=
  if i.val = 0 then ([],[0])
  else
    let tail := List.replicate (cutoff i) 0
    (Preset.a tail,Preset.z tail)

theorem table : ∀ i : Fin 11, cutoff i ≤ 32768 ∧ (0 < i.val → tier (cutoff i) = i.val) :=
  by decide +kernel

theorem distinctID : tag [] [0] = 0 :=
  (zero ..).mpr (by decide +kernel)

theorem specific (t : Bytes) (le : t.length ≤ 32768) :
    tag (Preset.a t) (Preset.z t) = tier t.length := by
  have same := (idEq ..).mpr (paired t)
  rw [tag,encode,ite_eq_left same,compare,equalSlots,available,Nat.min_eq_right le]

theorem realized (i : Fin 11) :
    tag (examplePair i).1 (examplePair i).2 = i.val := by
  rw [examplePair]
  split
  next z => exact distinctID.trans z.symm
  next nz =>
    have low : 0 < i.val := by omega
    obtain ⟨bound,eq⟩ := table i
    exact (specific (List.replicate (cutoff i) 0) (by simpa)).trans
      (by rw [List.length_replicate,eq low])

theorem distinguishing (x y : Fin 11) :
    SameAnswers (examplePair x).1 (examplePair x).2 (examplePair y).1 (examplePair y).2 ↔
      x = y := by
  rw [indistinguishable,realized,realized]
  exact Fin.ext_iff.symm

end Signature

end RCompress.Zlib.Preset
