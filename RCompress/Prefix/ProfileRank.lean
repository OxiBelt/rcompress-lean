import RCompress.Prefix.OpenProfile
import RCompress.Core.Numbering

namespace RCompress.PrefixCode.Threshold.Enumerate

def prefixSum (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n+1 => prefixSum f n + f n

def select (f : Nat → Nat) : Nat → Nat → Nat
  | 0,_ => 0
  | n+1,i => if i < prefixSum f n then select f n i else n

variable {n i j : Nat} {f : Nat → Nat}

theorem monotone (le : i ≤ j) : prefixSum f i ≤ prefixSum f j := by
  induction j with
  | zero => rw [show i = 0 by omega]; exact Nat.le_refl _
  | succ j ih =>
    by_cases eq : i = j+1
    · rw [eq]; exact Nat.le_refl _
    · rw [prefixSum]; exact Nat.le_trans (ih (by omega)) (Nat.le_add_right ..)

theorem located (valid : i < prefixSum f n) :
    let a := select f n i
    a < n ∧ prefixSum f a ≤ i ∧ i < prefixSum f a + f a := by
  induction n with
  | zero => contradiction
  | succ n ih =>
    rw [select]
    split
    next less =>
      have := ih less
      exact ⟨by omega,this.2⟩
    next =>
      rw [prefixSum] at valid
      exact ⟨by omega,by omega,valid⟩

theorem chosen (lt : j < n) (lo : prefixSum f j ≤ i) (hi : i < prefixSum f j + f j) :
    select f n i = j := by
  have valid : i < prefixSum f n :=
    Nat.lt_of_lt_of_le hi (show prefixSum f (j+1) ≤ _ from monotone lt)
  obtain ⟨_,a,b⟩ := located valid
  rcases Nat.lt_trichotomy j (select f n i) with small | eq | large
  · have := monotone (f := f) (i := j+1) small
    rw [prefixSum] at this
    omega
  · exact eq.symm
  · have := monotone (f := f) (i := select f n i+1) large
    rw [prefixSum] at this
    omega

def count : Nat → Nat → Nat → Nat
  | 0,_,_ => 1
  | r+1,p,b => prefixSum (fun a => count r a (b-a)) (min b (2*p)+1)

def rank (b : Nat) : List Nat → Nat
  | [] => 0
  | a :: xs => prefixSum (fun j => count xs.length j (b-j)) a + rank (b-a) xs

def unrank : Nat → Nat → Nat → Nat → List Nat
  | 0,_,_,_ => []
  | r+1,p,b,k =>
    let f := fun a => count r a (b-a)
    let a := select f (min b (2*p)+1) k
    a :: unrank r a (b-a) (k-prefixSum f a)

variable {r p b k : Nat} {xs : List Nat}

theorem encode (ok : Legal r p b xs) :
    rank b xs < count r p b ∧ unrank r p b (rank b xs) = xs := by
  induction xs generalizing r p b with
  | nil =>
    obtain ⟨rfl,_⟩ := ok
    exact ⟨Nat.zero_lt_succ 0,rfl⟩
  | cons a xs ih =>
    obtain ⟨rfl,⟨cap,path⟩,budget⟩ := ok
    rw [List.sum_cons] at budget
    obtain ⟨lt,back⟩ := ih (p := a) (b := b-a) ⟨rfl,path,by omega⟩
    let f := fun j => count xs.length j (b-j)
    have fits : a < min b (2*p)+1 := by omega
    have lo : prefixSum f a ≤ rank b (a::xs) := Nat.le_add_right ..
    have hi : rank b (a::xs) < prefixSum f a + f a := Nat.add_lt_add_left lt _
    constructor
    · exact Nat.lt_of_lt_of_le hi (show prefixSum f (a+1) ≤ _ from monotone fits)
    · rw [List.length_cons,unrank]
      rw [chosen fits lo hi,rank,Nat.add_sub_cancel_left,back]

theorem decode (valid : k < count r p b) :
    Legal r p b (unrank r p b k) ∧ rank b (unrank r p b k) = k := by
  induction r generalizing p b k with
  | zero =>
    have : k = 0 := by rw [count] at valid; omega
    exact ⟨⟨rfl,trivial,Nat.zero_le _⟩,this.symm⟩
  | succ r ih =>
    let f := fun a => count r a (b-a)
    let a := select f (min b (2*p)+1) k
    rw [count] at valid
    obtain ⟨lt,lo,hi⟩ := located valid
    change a < min b (2*p)+1 at lt
    change prefixSum f a ≤ k at lo
    change k < prefixSum f a + count r a (b-a) at hi
    obtain ⟨⟨len,path,budget⟩,back⟩ :=
      ih (p := a) (b := b-a) (k := k-prefixSum f a) (by omega)
    change Legal _ _ _ (a :: unrank r a (b-a) (k-prefixSum f a)) ∧
      rank b (a :: unrank r a (b-a) (k-prefixSum f a)) = k
    refine ⟨⟨by simp [len],⟨by omega,path⟩,by rw [List.sum_cons]; omega⟩,?_⟩
    rw [rank,len,back]
    exact Nat.add_sub_of_le lo

end RCompress.PrefixCode.Threshold.Enumerate
