import RCompress.Algorithms.StairSearch

namespace RCompress.Stair

def decode (n : Nat) : Nat → Nat → List Nat
  | 0,_ => []
  | d+1,key =>
    let x := slot n d key
    x::decode x d (key-below x d)

theorem inverse {n d key : Nat} (ok : key < volume n d) :
    Ordered n (decode n d key) ∧ (decode n d key).length = d ∧ rank (decode n d key) = key := by
  induction d generalizing n key with
  | zero =>
    rw [empty] at ok
    exact ⟨trivial,rfl,show 0 = key by omega⟩
  | succ d ih =>
    obtain ⟨le,l,r,_⟩ := valid ok
    rw [interval] at r
    have credit : key-below (slot n d key) d < volume (slot n d key) d := by omega
    obtain ⟨ord,len,eq⟩ := ih credit
    rw [decode]
    exact ⟨⟨le,ord⟩,by rw [List.length_cons,len],
      by rw [rank,len,eq,Nat.add_sub_of_le l]⟩

theorem sought {n x key d : Nat} (le : x ≤ n)
    (lo : below x d ≤ key) (hi : key < below (x+1) d) : slot n d key = x := by
  have ok : key < volume n (d+1) := by
    rw [← topBelow]
    exact Nat.lt_of_lt_of_le hi (mono _ (Nat.succ_le_succ le))
  obtain ⟨_,l,r,_⟩ := valid ok
  rcases Nat.lt_trichotomy (slot n d key) x with low|e|high
  · have := mono (i := slot n d key+1) d low;omega
  · exact e
  · have := mono (i := x+1) d high;omega

theorem roundtrip {n : Nat} {xs : List Nat} (ord : Ordered n xs) :
    decode n xs.length (rank xs) = xs := by
  induction xs generalizing n with
  | nil => rfl
  | cons x xs ih =>
    obtain ⟨le,tail⟩ := ord
    have chosen := sought le (Nat.le_add_right (below x xs.length) (rank xs))
      (by rw [interval];exact Nat.add_lt_add_left (range tail) _)
    rw [List.length_cons,rank,decode,chosen,Nat.add_sub_cancel_left,ih tail]

def load (n : Nat) : Nat → Nat → Nat
  | 0,_ => 0
  | d+1,key =>
    let (x,c) := search d key 0 n
    c + load x d (key-below x d)

theorem loadBound {n d key : Nat} (ok : key < volume n d) :
    load n d key ≤ d * (max 1 (2*n)).log2 := by
  induction d generalizing n key with
  | zero => simp [load]
  | succ d ih =>
    obtain ⟨le,l,r,calls⟩ := valid ok
    rw [interval] at r
    have less := ih (by omega : key-below (slot n d key) d < volume (slot n d key) d)
    have bound : (max 1 (2*slot n d key)).log2 ≤ (max 1 (2*n)).log2 :=
      (Nat.le_log2 (by omega)).mpr (Nat.le_trans (Nat.log2_self_le (by omega)) (by omega))
    rw [load,Nat.succ_mul,Nat.add_comm (d*_)]
    exact Nat.add_le_add calls (Nat.le_trans less (Nat.mul_le_mul_left _ bound))

end RCompress.Stair
