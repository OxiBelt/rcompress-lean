import RCompress.Formats.Zstd.Huffman.Pairs.StreamInversion

namespace RCompress.Zstd.Huffman.Pairs
open Wire PrefixCode

def flag (n : Nat) (u : UInt8) : Bool :=
  if n%2 = 0 then u == 1 else hi u == 1

def check (n : Nat) (bs : Bytes) : Bool :=
  bs.length == size n && flag n (bs.getLast?.getD 0)

theorem step_check (n : Nat) (u : UInt8) (us : Bytes) :
    check (n+2) (u::us) = check n us := by
  have eq : size (n+2) = size n + 1 := by unfold size;omega
  rw [check,check,List.length_cons,eq]
  by_cases empty : us = []
  · subst us
    simp [size]
  · rw [List.getLast?_cons_of_ne_nil empty]
    simp [flag,show (n+2)%2 = n%2 by omega]

theorem exact_check (a : Origin) (out : Bytes) (n : Nat) (bs : Bytes) :
    (readInto a out n bs).isSome = check n bs := by
  induction bs generalizing out n with
  | nil =>
    have h : 0 < size n := by unfold size;omega
    have short : check n [] = false := by simp [check,Ne.symm (Nat.ne_of_gt h)]
    rw [short]
    rcases n with _|_|m <;> rfl
  | cons u us ih =>
    rcases n with _|_|m
    · cases us with
      | nil => by_cases e : u = 1 <;> simp [e,readInto,check,size,flag]
      | cons => simp [check,size,readInto]
    · cases us with
      | nil => by_cases e : hi u = 1 <;> simp [e,readInto,check,size,flag]
      | cons => simp [check,size,readInto]
    · rw [readInto,ih,step_check]

theorem test (a : Origin) (n : Nat) (bs : Bytes) :
    (readStream (book a).alphabet n bs).isSome = check n bs := by
  rw [← exactRead,read,exact_check]

def checkArray (n : Nat) (bs : Array UInt8) :=
  bs.size == size n && flag n (bs[bs.size-1]?.getD 0)

theorem probe (a : Origin) (n : Nat) (bs : Array UInt8) :
    (readStream (book a).alphabet n bs.toList).isSome = checkArray n bs := by
  rw [test,check,checkArray,List.getLast?_eq_getElem?,Array.length_toList,Array.getElem?_toList]

theorem lastOnly (n : Nat) (p : Bytes) (h : p.length = n/2) (u : UInt8) :
    check n (p++[u]) = flag n u := by
  simp [check,size,h]

theorem indispensable (n : Nat) (p : Bytes) (h : p.length = n/2) :
    check n (p++[if n%2 = 0 then 1 else 16]) = true ∧ check n (p++[0]) = false := by
  rw [lastOnly n p h,lastOnly n p h]
  unfold flag
  split <;> decide

end RCompress.Zstd.Huffman.Pairs
