import RCompress.Formats.Zstd.Templates.FrameDecode

namespace RCompress.Zstd.Templates
open Wire Huffman

def readSeriesFast (p : Policy) (k : Nat) (xs : Bytes) : Option Bytes := do
  if xs = [] then none else
    let fs ← readSeries (xs.length / 8) xs
    concatenate (readFrame p) k fs

theorem decode_eq : readSeriesFast = Zstd.decode := by
  funext p k xs
  rw [readSeriesFast,readFrame_eq]
  rfl

theorem exact (p : Policy) (k : Nat) (raw xs : Bytes) :
    readSeriesFast p k raw = some xs ↔ Stream p raw xs ∧ xs.length ≤ k := by
  rw [decode_eq]
  exact decode_iff ..

theorem roundtrip (base : Literals.Scheme) (src : Group.Source) (n : Nat) (rule : WindowRule)
    {k : Nat} {xs : Bytes} (enough : xs.length ≤ k) :
    readSeriesFast (Group.profile rule) k (build base src n xs) = some xs := by
  rw [decode_eq,wire]
  exact Group.roundtrip _ _ _ enough

theorem append (base : Literals.Scheme) (l r : Group.Source) (n m : Nat)
    (rule : WindowRule) (xs ys : Bytes) :
    readSeriesFast (Group.profile rule) (xs.length+ys.length)
      (build base l n xs ++ build base r m ys) = some (xs++ys) := by
  rw [wire,wire]
  exact (exact ..).mpr ⟨stream_join (valid _ _ _ _ _).1 (valid _ _ _ _ _).1,
    Nat.le_of_eq List.length_append⟩

end RCompress.Zstd.Templates
