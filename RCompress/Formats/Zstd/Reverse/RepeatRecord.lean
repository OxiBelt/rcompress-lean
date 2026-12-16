import RCompress.Formats.Zstd.Reverse.PackedRepeatKeys

namespace RCompress.Zstd.Backward.Record

def Small (n : Nat) := 0 < n ∧ n < 131072

def put (a : Option Nat) := a.getD 0

def take (n : Nat) : Option Nat := if n = 0 then none else some n

theorem field {a : Option Nat} (ok : InField Small a) :
    put a < 131072 ∧ take (put a) = a := by
  cases a with
  | none => exact ⟨by decide,rfl⟩
  | some n =>
    have h := ok n rfl
    exact ⟨h.2,ite_eq_right (Nat.ne_of_gt h.1)⟩

def mode : Link → Nat
  | .firstPair => 0
  | .same => 1
  | .lastPair => 2
  | .minus => 3

def readMode : Nat → Link
  | 0 => .firstPair
  | 1 => .same
  | 2 => .lastPair
  | _ => .minus

def value (q : Cube) (k : Link) :=
  mode k + 4*(put q.first + 131072*(put q.second + 131072*put q.third))

def restore (n : Nat) : Cube × Link :=
  (⟨take (n/4%131072),take (n/524288%131072),take (n/68719476736)⟩,
   readMode (n%4))

theorem data {q : Cube} (ok : q.Inside Small) (k : Link) :
    value q k < 2^53 ∧ restore (value q k) = (q,k) := by
  have ⟨a,first⟩ := field ok.1
  have ⟨b,second⟩ := field ok.2.1
  have ⟨c,third⟩ := field ok.2.2
  have low : mode k < 4 := by cases k <;> decide
  have h1 : value q k / 4 % 131072 = put q.first := by unfold value;omega
  have h2 : value q k / 524288 % 131072 = put q.second := by unfold value;omega
  have h3 : value q k / 68719476736 = put q.third := by unfold value;omega
  have h4 : value q k % 4 = mode k := by unfold value;omega
  have link : readMode (mode k) = k := by cases k <;> rfl
  refine ⟨by unfold value;omega,?_⟩
  rw [restore,h1,h2,h3,h4,first,second,third,link]

theorem nonzero {q : Cube} (ok : q.Inside Small) (k : Link) :
    value q (normalize q k) ≠ 0 := by
  intro eq
  have inv := (data ok (normalize q k)).2
  rw [eq] at inv
  have bad : (Backward.any,Link.firstPair) = (q,normalize q k) := inv
  obtain ⟨same,link⟩ := Prod.mk.inj bad
  subst q
  cases k <;> contradiction

def encode : Packed → BitVec 53
  | none => 0
  | some (q,k) => BitVec.ofNat 53 (value q (normalize q k))

def decode (b : BitVec 53) : Packed :=
  if b.toNat = 0 then none else some (restore b.toNat)

theorem exact {x : Packed} (ok : Stored Small x) : decode (encode x) = pack x := by
  cases x with
  | none => rfl
  | some u =>
    obtain ⟨q,k⟩ := u
    have valid := ok q k rfl
    have ⟨lt,inv⟩ := data valid (normalize q k)
    rw [encode,decode,BitVec.toNat_ofNat,Nat.mod_eq_of_lt lt,ite_eq_right (nonzero valid k),
      inv,pack]

theorem roundtrip {x : Packed} (ok : Stored Small x) :
    expand (decode (encode x)) = expand x := by rw [exact ok,Backward.recover]

theorem canonical_word {x y : Packed} (left : Stored Small x) (right : Stored Small y) :
    encode x = encode y ↔ ∀ n r, (expand x).Holds n r ↔ (expand y).Holds n r := by
  rw [← canonical]
  constructor
  · intro eq
    rw [← exact left,← exact right,eq]
  · intro h
    have stable (z : Packed) : encode (pack z) = encode z := by
      cases z with
      | none => rfl
      | some pair =>
        obtain ⟨q,k⟩ := pair
        have idempotent : normalize q (normalize q k) = normalize q k :=
          separate _ _ _ (sound _ _)
        rw [pack,encode,encode,idempotent]
    rw [← stable x,← stable y,h]

end RCompress.Zstd.Backward.Record
