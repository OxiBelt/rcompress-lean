import RCompress.Core.Fields

namespace RCompress.Wire

def octet (x : UInt8) : Bits := low 8 x.toNat

def unpack (xs : List UInt8) : Bits := xs.flatMap octet

@[simp] theorem octet_length (x : UInt8) : (octet x).length = 8 := low_length ..

@[simp] theorem octet_value (x : UInt8) : value (octet x) = x.toNat :=
  value_low x.toNat_lt

theorem octet_inverse {bs : Bits} (len : bs.length = 8) :
    octet (UInt8.ofNat (value bs)) = bs := by
  have ok : value bs < 2^8 := len ▸ value_bound bs
  rw [octet, UInt8.toNat_ofNat', Nat.mod_eq_of_lt ok, ← len, low_value]

@[simp] theorem unpack_nil : unpack [] = [] := rfl

theorem unpack_cons (x : UInt8) (xs : List UInt8) :
    unpack (x :: xs) = octet x ++ unpack xs := rfl

theorem unpack_append (xs ys : List UInt8) : unpack (xs ++ ys) = unpack xs ++ unpack ys :=
  List.flatMap_append

@[simp] theorem unpack_length (xs : List UInt8) : (unpack xs).length = 8 * xs.length := by
  induction xs with
  | nil => simp
  | cons x xs ih => simp [unpack_cons, ih, Nat.mul_succ, Nat.add_comm]

/-- Number of bits needed to get back to a byte boundary. -/
def padding (n : Nat) := (8 - n % 8) % 8

def align (bs : Bits) := bs ++ List.replicate (padding bs.length) false

@[simp] theorem aligned (bs : Bits) : (align bs).length % 8 = 0 := by
  simp only [align, padding, List.length_append, List.length_replicate]
  omega

theorem padding_min {n k : Nat} (ok : (n + k) % 8 = 0) : padding n ≤ k := by
  unfold padding
  omega

theorem align_already {bs : Bits} (ok : bs.length % 8 = 0) : align bs = bs := by
  simp [align, padding, ok]

/-- Read complete groups of eight. The caller supplies an aligned list. -/
def groups (bs : Bits) : List UInt8 :=
  if bs = [] then []
  else UInt8.ofNat (value (bs.take 8)) :: groups (bs.drop 8)
termination_by bs.length
decreasing_by
  rw [List.length_drop]
  have : 0 < bs.length := List.length_pos_iff.mpr (by assumption)
  omega

theorem unpack_groups (bs : Bits) (ok : bs.length % 8 = 0) : unpack (groups bs) = bs := by
  rw [groups]
  split
  next e => simp [e]
  next ne =>
    have pos := List.length_pos_iff.mpr ne
    have len : (bs.take 8).length = 8 := by rw [List.length_take]; omega
    rw [unpack_cons, octet_inverse len, unpack_groups _ (by rw [List.length_drop]; omega),
      List.take_append_drop]
termination_by bs.length
decreasing_by
  rw [List.length_drop]
  omega

theorem groups_unpack (xs : List UInt8) : groups (unpack xs) = xs := by
  induction xs with
  | nil => simp [groups]
  | cons x xs ih =>
    have ne : unpack (x :: xs) ≠ [] := by
      apply List.ne_nil_of_length_pos
      simp
    rw [groups, ite_eq_right ne, unpack_cons]
    have take : (octet x ++ unpack xs).take 8 = octet x :=
      octet_length x ▸ (List.take_left (l₁ := octet x) (l₂ := unpack xs))
    have drop : (octet x ++ unpack xs).drop 8 = unpack xs :=
      octet_length x ▸ (List.drop_left (l₁ := octet x) (l₂ := unpack xs))
    rw [take, drop, ih, octet_value, UInt8.ofNat_toNat]

def pack (bs : Bits) : List UInt8 := groups (align bs)

theorem unpack_pack (bs : Bits) : unpack (pack bs) = align bs :=
  unpack_groups _ (aligned _)

@[simp] theorem pack_unpack (xs : List UInt8) : pack (unpack xs) = xs := by
  rw [pack, align_already (by simp), groups_unpack]

theorem pack_length (bs : Bits) : (pack bs).length = (bs.length + 7) / 8 := by
  have e := unpack_length (pack bs)
  rw [unpack_pack, align, List.length_append, List.length_replicate, padding] at e
  omega

theorem unpack_injective {xs ys : List UInt8} (eq : unpack xs = unpack ys) : xs = ys := by
  simpa using congrArg pack eq

theorem pack_append (xs : List UInt8) (bits : Bits) :
    pack (unpack xs ++ bits) = xs ++ pack bits := by
  apply unpack_injective
  rw [unpack_pack, unpack_append, unpack_pack]
  simp only [align, List.length_append, unpack_length, List.append_assoc]
  have e : padding (8 * xs.length + bits.length) = padding bits.length := by
    unfold padding
    omega
  rw [e]

end RCompress.Wire
