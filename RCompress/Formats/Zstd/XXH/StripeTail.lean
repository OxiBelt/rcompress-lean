import RCompress.Formats.Zstd.XXH.StripeMemo

namespace RCompress.Zstd.XXH.Periodic

def tailMix (acc x : UInt64) := rot (acc ^^^ mix 0 x) 27 * p1 + p4

def mop (get : Nat → UInt64) (m i : Nat) (acc : UInt64) :=
  m.fold (fun j _ h => tailMix h (get (i+j))) acc

theorem next (get : Nat → UInt64) (m i : Nat) (acc : UInt64) :
    mop get (m+1) i acc = tailMix (mop get m i acc) (get (i+m)) := Nat.fold_succ ..

theorem first (a : Array UInt8) (d i r : Nat) (acc : UInt64) :
    ending acc (fragment a d (8*i) (8+r)) =
      ending (tailMix acc (word a d i)) (fragment a d (8*(i+1)) r) := by
  have fits : 8 ≤ 8+r := by omega
  conv => lhs;rw [ending,size,ite_eq_left fits,take fits,drop fits]
  simp only [word,tailMix,Nat.add_sub_cancel_left,Nat.mul_add,Nat.mul_one]

theorem flush_eq (a : Array UInt8) (d i m r : Nat) (acc : UInt64) :
    ending (mop (word a d) m i acc) (fragment a d (8*(i+m)) r) =
      ending acc (fragment a d (8*i) (8*m+r)) := by
  induction m generalizing r with
  | zero => simp only [mop,Nat.fold_zero,Nat.mul_zero,Nat.zero_add,Nat.add_zero]
  | succ m ih =>
    conv => rhs;rw [show 8*(m+1)+r = 8*m+(8+r) by omega,← ih,first]
    simp only [next,Nat.add_assoc]

def fast (a : Array UInt8) (d n pins : Nat) :=
  let chunks := n/32
  let t := table a d pins
  let get := lookup a d t
  let seed := if n < 32 then p5 else combine (run get chunks)
  let rest := fragment a d (8*(n/8)) (n%8)
  avalanche (ending (mop get ((n%32)/8) (4*chunks) (seed+UInt64.ofNat n)) rest)

theorem fast_eq {d : Nat} (hd : 0 < d) (a : Array UInt8) (n pins : Nat) :
    fast a d n pins = hash (LZ.periodic a.toList d n) := by
  rw [← exact64 hd a n pins]
  have len : 4*(n/32)+n%32/8 = n/8 := by omega
  have e := flush_eq a d (4*(n/32)) (n%32/8) (n%8)
  rw [len,show 8*(4*(n/32)) = 32*(n/32) by omega,
    show 8*(n%32/8)+n%8 = n%32 by omega] at e
  simp only [fast,evaluate,agrees hd,e,finalize]

end RCompress.Zstd.XXH.Periodic
