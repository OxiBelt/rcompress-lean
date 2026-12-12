import RCompress.Core.Packing

/-!
Arithmetic alternative to traversing a list per field. Concatenate bounded
words by shifted addition. Extract by division and remainder. The logical
capacity bound is on payload bits and excludes Lean's Nat representation.
-/
namespace RCompress.Wire

theorem value_append (a b : Bits) : value (a ++ b) = value a + 2^a.length * value b := by
  induction a with
  | nil => simp [value]
  | cons bit a ih =>
    rw [List.cons_append, value, ih, value, List.length_cons, Nat.pow_succ,
        Nat.mul_add, Nat.mul_comm (2^a.length) 2, Nat.mul_assoc, Nat.add_assoc]

structure Reservoir where
  data : Nat
  size : Nat
  deriving Repr, DecidableEq, BEq

namespace Reservoir

def ofBits (bs : Bits) : Reservoir := ⟨value bs, bs.length⟩
def bits (r : Reservoir) := low r.size r.data
def Valid (r : Reservoir) := r.data < 2^r.size

def join (r q : Reservoir) : Reservoir := ⟨r.data + 2^r.size * q.data, r.size + q.size⟩

def pull (r : Reservoir) (w : Nat) : Option (Nat × Reservoir) :=
  if w ≤ r.size then some (r.data % (2^w), ⟨r.data / (2^w), r.size - w⟩) else none

variable {r q : Reservoir} {w : Nat}

@[simp] theorem bits_ofBits (bs : Bits) : (ofBits bs).bits = bs := low_value bs
@[simp] theorem ofBits_valid (bs : Bits) : (ofBits bs).Valid := value_bound bs

theorem Valid.repr (ok : Valid r) : ofBits r.bits = r := by
  simp [ofBits, bits, value_low (show r.data < 2^r.size from ok)]

theorem ofBits_append (a b : Bits) :
    ofBits (a ++ b) = (ofBits a).join (ofBits b) := by
  simp [ofBits, join, value_append]

theorem join_valid (vr : Valid r) (vq : Valid q) : Valid (r.join q) := by
  rw [← vr.repr, ← vq.repr, ← ofBits_append]
  exact ofBits_valid _

theorem join_bits (vr : Valid r) (vq : Valid q) :
    (r.join q).bits = r.bits ++ q.bits := by
  simpa [vr.repr, vq.repr] using congrArg bits (ofBits_append r.bits q.bits).symm

theorem pull_append (a b : Bits) :
    (ofBits (a ++ b)).pull a.length = some (value a, ofBits b) := by
  simp [pull, ofBits, value_append, Nat.add_mul_mod_self_left,
    Nat.add_mul_div_left _ _ (Nat.two_pow_pos _), Nat.div_eq_of_lt (value_bound a),
    Nat.mod_eq_of_lt (value_bound a)]

theorem pull_exact (w : Nat) (bs : Bits) :
    (ofBits bs).pull w =
      (readLow w bs).map (fun (x, tail) => (x, ofBits tail)) := by
  by_cases le : w ≤ bs.length
  · have len : (bs.take w).length = w := by simp [Nat.min_eq_left le]
    have split := pull_append (bs.take w) (bs.drop w)
    rw [List.take_append_drop, len] at split
    simp [split, readLow, readWith, len]
  · simp [ofBits, pull, le, readLow, readWith]
    omega

/-- Minimal number of complete input bytes needed for the next request. -/
def needed (w available : Nat) := (w - available + 7) / 8

theorem minimal_refill (w available k : Nat) :
    needed w available ≤ k ↔ w ≤ available + 8*k := by
  unfold needed
  omega

theorem refill_bound (w available : Nat) :
    available + 8*needed w available ≤ max available (w+7) := by
  unfold needed
  omega

def refill (r : Reservoir) (xs : List UInt8) :=
  xs.foldl (fun acc b => acc.join ⟨b.toNat, 8⟩) r

theorem refill_repr (bs : Bits) (xs : List UInt8) :
    (ofBits bs).refill xs = ofBits (bs ++ unpack xs) := by
  induction xs generalizing bs with
  | nil => simp [refill]
  | cons x xs ih =>
    have word : ofBits (octet x) = ⟨x.toNat, 8⟩ := by simp [ofBits]
    rw [unpack_cons, ← List.append_assoc, ← ih, ofBits_append, word]
    rfl

/-- On starvation the original state and bytes remain with the caller. -/
def request (r : Reservoir) (xs : List UInt8) (w : Nat) :
    Option (Nat × Reservoir × List UInt8) :=
  let k := needed w r.size
  let q := r.refill (xs.take k)
  (q.pull w).map fun (x, tail) => (x, tail, xs.drop k)

def observe (result : Option (Nat × Reservoir × List UInt8)) :=
  result.map fun (x, buf, rest) => (x, buf.bits ++ unpack rest)

theorem read_append (bs rest : Bits) (le : w ≤ bs.length) :
    readLow w (bs ++ rest) = some (value (bs.take w), bs.drop w ++ rest) := by
  simp [readLow, readWith, List.take_append_of_le_length le,
    List.drop_append_of_le_length le, Nat.min_eq_left le]

theorem read_short (bs : Bits) (lt : bs.length < w) : readLow w bs = none := by
  simp [readLow, readWith, Nat.min_eq_right (Nat.le_of_lt lt), Nat.ne_of_lt lt]

theorem request_exact (bs : Bits) (xs : List UInt8) (w : Nat) :
    observe ((ofBits bs).request xs w) = readLow w (bs ++ unpack xs) := by
  let k := needed w bs.length
  have split : bs ++ unpack xs =
      bs ++ unpack (xs.take k) ++ unpack (xs.drop k) := by
    rw [List.append_assoc, ← unpack_append, List.take_append_drop]
  have size : (ofBits bs).size = bs.length := rfl
  simp only [request, size, refill_repr, pull_exact]
  by_cases enough : k ≤ xs.length
  · have le : w ≤ (bs ++ unpack (xs.take k)).length := by
      rw [List.length_append, unpack_length, List.length_take, Nat.min_eq_left enough]
      exact (minimal_refill ..).mp (Nat.le_refl _)
    rw [split, read_append _ _ le]
    have pre : readLow w (bs ++ unpack (xs.take k)) =
        some (value ((bs ++ unpack (xs.take k)).take w), (bs ++ unpack (xs.take k)).drop w) := by
      simpa using read_append _ [] le
    change observe (Option.map _ (Option.map _ (readLow w (bs ++ unpack (xs.take k))))) = _
    simp [pre, observe]
    rfl
  · have lt : (bs ++ unpack xs).length < w := by
      rw [List.length_append, unpack_length]
      exact Nat.lt_of_not_ge (fun e => enough ((minimal_refill ..).mpr e))
    have all : xs.take (needed w bs.length) = xs := List.take_of_length_le (by omega)
    simp only [all, read_short _ lt, Option.map_none, observe]

theorem pull_valid {x : Nat} (valid : r.Valid) (e : r.pull w = some (x, q)) :
    q.Valid ∧ q.size + w = r.size ∧ x < 2^w := by
  unfold pull at e
  split at e
  next le =>
    cases e
    refine ⟨?_, Nat.sub_add_cancel le, Nat.mod_lt _ (Nat.two_pow_pos _)⟩
    change r.data / 2^w < 2^(r.size-w)
    rw [Nat.div_lt_iff_lt_mul (Nat.two_pow_pos _), ← Nat.pow_add, Nat.sub_add_cancel le]
    exact valid
  next => contradiction

theorem request_bounds {x : Nat} {xs rest : List UInt8}
    (valid : r.Valid) (short : r.size ≤ 7) (e : r.request xs w = some (x,q,rest)) :
    q.Valid ∧ q.size ≤ 7 ∧ x < 2^w ∧
      q.size + w + 8 * rest.length = r.size + 8 * xs.length := by
  let k := needed w r.size
  let loaded := r.refill (xs.take k)
  obtain ⟨⟨y, buf⟩, got, eq⟩ := Option.map_eq_some_iff.mp e
  change (y, buf, xs.drop k) = (x, q, rest) at eq
  cases eq
  have repr : loaded = ofBits (r.bits ++ unpack (xs.take k)) := by
    rw [← refill_repr, valid.repr]
  have len : loaded.size = r.size + 8 * min k xs.length := by
    rw [repr]
    simp [ofBits, bits]
  have cap : loaded.size ≤ w + 7 := by
    have := refill_bound w r.size
    unfold k at len
    omega
  have ok : loaded.Valid := repr.symm ▸ ofBits_valid _
  obtain ⟨v, sum, lt⟩ := pull_valid ok got
  refine ⟨v, by omega, lt, ?_⟩
  rw [List.length_drop]
  omega

end Reservoir
end RCompress.Wire
