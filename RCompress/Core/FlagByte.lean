import RCompress.Core.Reservoir
import RCompress.Spec.LZ

namespace RCompress.Wire

def clear (k : Nat) (x : UInt8) := UInt8.ofNat (x.toNat-2^k)

def reset (bs : Bytes) (i : Nat) := bs.modify (i/8) (clear (i%8))

theorem beforeOne {bs : Bits} {i : Nat} (live : bs[i]? = some true) :
    2^i ≤ value bs := by
  induction bs generalizing i with
  | nil => contradiction
  | cons b bs ih =>
    cases i with
    | zero =>
      have yes : b = true := Option.some.inj live
      subst b;simp [value]
    | succ i =>
      have enough := ih (i := i) live
      rw [Nat.pow_succ,value];omega

theorem cleared {xs : Bytes} {i : Nat} (hit : (unpack xs)[i]? = some true) :
    value (unpack xs) = value (unpack (reset xs i)) + 2^i := by
  induction xs generalizing i with
  | nil => contradiction
  | cons b xs ih =>
    rw [unpack_cons] at hit
    by_cases low : i < 8
    · rw [List.getElem?_append_left (by simpa using low)] at hit
      have le := beforeOne hit
      rw [octet_value] at le
      rw [reset,Nat.div_eq_of_lt low,Nat.mod_eq_of_lt low]
      change value (unpack (b::xs)) = value (unpack (clear i b::xs))+_
      rw [unpack_cons,unpack_cons,value_append,value_append,octet_value,octet_value,
        octet_length,octet_length,clear,UInt8.toNat_ofNat',Nat.mod_eq_of_lt (by
          exact Nat.lt_of_le_of_lt (Nat.sub_le ..) b.toNat_lt : b.toNat-2^i < 2^8)]
      omega
    · rw [List.getElem?_append_right (by simpa using Nat.le_of_not_lt low),octet_length] at hit
      have eq := ih hit
      rw [reset,show i/8 = (i-8)/8+1 by omega,show i%8 = (i-8)%8 by omega]
      change value (unpack (b::xs)) = value (unpack (b::reset xs (i-8)))+_
      rw [unpack_cons,unpack_cons,value_append,value_append,octet_length,eq,
        Nat.mul_add,← Nat.pow_add,show 8+(i-8) = i by omega,Nat.add_assoc]

theorem clearedBit {xs : Bytes} {pre tail : Bits}
    (form : unpack xs = pre ++ true::tail) :
    unpack (reset xs pre.length) = pre ++ false::tail := by
  have one : (unpack xs)[pre.length]? = some true := by
    rw [form,List.getElem?_append_right (Nat.le_refl _),Nat.sub_self];rfl
  have val := cleared one
  have len : (unpack (reset xs pre.length)).length = (pre++false::tail).length := by
    rw [unpack_length,reset,List.length_modify,← unpack_length,form]
    simp
  have same : value (unpack (reset xs pre.length)) = value (pre++false::tail) := by
    rw [form,value_append,value,Bool.toNat_true,Nat.mul_add,Nat.mul_one] at val
    rw [value_append,value,Bool.toNat_false,Nat.zero_add]
    omega
  rw [← low_value (unpack (reset xs pre.length)),len,same,low_value]

end RCompress.Wire
