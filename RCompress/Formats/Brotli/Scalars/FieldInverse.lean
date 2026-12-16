import RCompress.Formats.Brotli.Scalars.ScalarFields

namespace RCompress.Brotli.Scalars

def tailByte (tag n : Nat) := UInt8.ofNat (tag*64+n%64)

def assemble (s : Fixed) (n : Nat) : Bytes :=
  match s with
  | .passthrough raw => raw
  | .seven => [UInt8.ofNat (n%128)]
  | .eleven b => [UInt8.ofNat (192+(n/64)%32),tailByte b n]
  | .sixteen b c =>
    [UInt8.ofNat (224+(n/4096)%16),tailByte b (n/64),tailByte c n]
  | .twentyOne b c d =>
    [UInt8.ofNat (240+(n/262144)%8),tailByte b (n/4096),tailByte c (n/64),tailByte d n]

def restore (v : Image) := assemble v.shape v.value

theorem reconstruct (xs : Bytes) : restore (image xs) = xs := by
  unfold image
  split
  next x =>
    split
    next h =>
      have low := (classifies x).1.mp h
      simp [restore,assemble,Nat.mod_eq_of_lt low]
    next => rfl
  next x y =>
    have := y.toNat_lt
    split
    next h =>
      have bound := (classifies x).2.1.mp h
      simp only [restore,assemble,tailByte,List.cons.injEq,← UInt8.toNat_inj,UInt8.toNat_ofNat',and_true]
      omega
    next => rfl
  next x y z =>
    have := y.toNat_lt
    have := z.toNat_lt
    split
    next h =>
      have bound := (classifies x).2.2.1.mp h
      simp only [restore,assemble,tailByte,List.cons.injEq,← UInt8.toNat_inj,UInt8.toNat_ofNat',and_true]
      omega
    next => rfl
  next x y z w =>
    have := y.toNat_lt
    have := z.toNat_lt
    have := w.toNat_lt
    split
    next h =>
      have bound := (classifies x).2.2.2.1.mp h
      simp only [restore,assemble,tailByte,List.cons.injEq,← UInt8.toNat_inj,UInt8.toNat_ofNat',and_true]
      omega
    next => rfl
  next => rfl

theorem faithful {xs ys : Bytes} : image xs = image ys ↔ xs = ys := by
  constructor
  · intro eq
    rw [← reconstruct xs,eq,reconstruct]
  · exact congrArg image

end RCompress.Brotli.Scalars
