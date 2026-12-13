import RCompress.Pipeline.StridePhases
import RCompress.Algorithms.Periodic
import RCompress.Formats.Zstd.Checksum

namespace RCompress.Zstd.XXH.Periodic
open LZ.Exchange

def fragment (a : Array UInt8) (d start n : Nat) : Bytes :=
  (List.range n).map fun j => a[a.size-d+(start+j)%d]?.getD 0

variable {a : Array UInt8} {d start n m i : Nat}

@[simp] theorem size : (fragment a d start n).length = n := by simp [fragment]

theorem all (a : Array UInt8) (d n : Nat) :
    fragment a d 0 n = LZ.periodic a.toList d n := by
  simp [fragment,LZ.periodic,LZ.lane,LZ.origin]

theorem split (a : Array UInt8) (d start n m : Nat) :
    fragment a d start (n+m) = fragment a d start n ++ fragment a d (start+n) m := by
  simp only [fragment,List.range_add,List.map_append,List.map_map,Function.comp_def,Nat.add_assoc]

theorem take (h : n ≤ m) :
    (fragment a d start m).take n = fragment a d start n := by
  have eq := split a d start n (m-n)
  rw [Nat.add_sub_of_le h] at eq
  rw [eq,List.take_left' size]

theorem drop (h : n ≤ m) :
    (fragment a d start m).drop n = fragment a d (start+n) (m-n) := by
  have eq := split a d start n (m-n)
  rw [Nat.add_sub_of_le h] at eq
  rw [eq,List.drop_left' size]

theorem periodic (hd : 0 < d) (w i n : Nat) :
    fragment a d (w * (i % quota d w)) n = fragment a d (w*i) n := by
  unfold fragment
  apply List.map_congr_left
  intro b _
  rw [Nat.add_mod (w*(i % quota d w)) b d,phase hd,Nat.add_mod (w*i)]

def word (a : Array UInt8) (d i : Nat) := load (fragment a d (8*i) 8)

def group (get : Nat → UInt64) (v : Lanes) (i : Nat) : Lanes :=
  ⟨mix v.a (get i), mix v.b (get (i+1)), mix v.c (get (i+2)), mix v.d (get (i+3))⟩

theorem stripe_eq (a : Array UInt8) (v : Lanes) (d i : Nat) :
    stripe v (fragment a d (8*i) 32) = group (word a d) v i := by
  simp only [group,word,stripe,drop (by decide : 8 ≤ 32),drop (by decide : 16 ≤ 32),
    drop (by decide : 24 ≤ 32),take (by decide : 8 ≤ 32),take (by decide : 8 ≤ 32-8),
    take (by decide : 8 ≤ 32-16),Nat.mul_add, Nat.reduceMul,Nat.reduceSub]

end RCompress.Zstd.XXH.Periodic
