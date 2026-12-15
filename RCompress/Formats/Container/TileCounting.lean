import RCompress.Formats.Container.TileWords

namespace RCompress.Container.Tiles

structure Window where
  here : Nat
  one : Nat
  two : Nat
  three : Nat
  deriving Repr, BEq, DecidableEq

def Window.step (s : Window) : Window :=
  ⟨s.one,s.two,s.three,s.three+2*s.here⟩

def base : Window := ⟨1,1,1,1⟩

def state : Nat → Window
  | 0 => base
  | n+1 => (state n).step

def count (n : Nat) := (state n).here

theorem recurrence (n : Nat) : count (n+4) = count (n+3)+2*count n := rfl

theorem tally (n : Nat) : (words n).length = count n := by
  induction n using words.induct with
  | case1 | case2 | case3 | case4 => rfl
  | case5 n i j =>
    rw [words,List.length_append,List.length_append,List.length_map,List.length_map,
      List.length_map,i,j,recurrence]
    omega

theorem positive (n : Nat) : 0 < count n := by
  induction n using words.induct with
  | case1 | case2 | case3 | case4 => decide
  | case5 n i j => rw [recurrence];omega

theorem next (n : Nat) : count n ≤ count (n+1) := by
  rcases n with _|⟨_|⟨_|n⟩⟩
  · decide
  · decide
  · decide
  · change count (n+3) ≤ count (n+4)
    rw [recurrence];omega

def roll (s : Window) : Nat → Window
  | 0 => s
  | n+1 => roll s.step n

theorem roll_eq (m n : Nat) : roll (state m) n = state (m+n) := by
  induction n generalizing m with
  | zero => rfl
  | succ n ih =>
    rw [roll,show (state m).step = state (m+1) from rfl,ih,Nat.add_right_comm,Nat.add_assoc]

end RCompress.Container.Tiles

namespace RCompress.Container.Tiles

def rank : Word → Nat
  | [] => 0
  | none::xs => rank xs
  | some b::xs => count (span xs+3) + b.toNat*count (span xs) + rank xs

def decode : Nat → Nat → Word
  | 0, _ => []
  | 1, _ => [none]
  | 2, _ => [none,none]
  | 3, _ => [none,none,none]
  | n+4, i =>
    let t := count (n+3)
    let k := count n
    if i < t then none :: decode (n+3) i
    else if i < t+k then some false :: decode n (i-t)
    else some true :: decode n (i-t-k)

theorem range (xs : Word) : rank xs < count (span xs) := by
  induction xs with
  | nil => exact positive _
  | cons a xs ih =>
    cases a with
    | none => exact Nat.lt_of_lt_of_le ih (next _)
    | some b =>
      rw [rank,span,recurrence]
      cases b <;> simp only [Bool.toNat_true,Bool.toNat_false,Nat.zero_mul,Nat.one_mul] <;> omega

theorem unrank {n i : Nat} (h : i < count n) :
    span (decode n i) = n ∧ rank (decode n i) = i := by
  induction n using words.induct generalizing i with
  | case1 | case2 | case3 | case4 =>
    change i < 1 at h
    rw [show i = 0 by omega]
    exact ⟨rfl,rfl⟩
  | case5 n left right =>
    rw [recurrence] at h
    rw [decode]
    split
    next small =>
      obtain ⟨size,value⟩ := left small
      rw [span,size,rank,value];exact ⟨rfl,rfl⟩
    next =>
      split
      next =>
        obtain ⟨size,value⟩ := right (i := i-count (n+3)) (by omega)
        rw [span,size,rank,size,value,Bool.toNat_false,Nat.zero_mul]
        omega
      next =>
        obtain ⟨size,value⟩ := right (i := i-count (n+3)-count n) (by omega)
        rw [span,size,rank,size,value,Bool.toNat_true,Nat.one_mul]
        omega

end RCompress.Container.Tiles

namespace RCompress.Container.Tiles

theorem left {n i : Nat} (small : i < count n) :
    decode (n+1) i = none::decode n i := by
  rcases n with _|⟨_|⟨_|n⟩⟩
  · rfl
  · rfl
  · rfl
  · change decode (n+4) i = _
    rw [decode,ite_eq_left small]

theorem restore (xs : Word) : decode (span xs) (rank xs) = xs := by
  induction xs with
  | nil => rfl
  | cons a xs ih =>
    have small := range xs
    cases a with
    | none => rw [span,rank,left small,ih]
    | some b =>
      cases b
      · rw [span,rank,Bool.toNat_false,Nat.zero_mul,Nat.add_zero (count _),decode,
          ite_eq_right (by omega),ite_eq_left (by omega),Nat.add_sub_cancel_left,ih]
      · rw [span,rank,Bool.toNat_true,Nat.one_mul,decode,
          ite_eq_right (by omega),ite_eq_right (by omega)]
        rw [show count (span xs+3)+count (span xs)+rank xs-count (span xs+3)-count (span xs)
          = rank xs by omega,ih]

abbrev Sized (n : Nat) := {xs : Word // span xs = n}

def codes (n : Nat) : Numbering (Sized n) where
  count := count n
  positive := positive n
  rank xs := rank xs.val
  unrank i := ⟨decode n (i%count n),(unrank (Nat.mod_lt _ (positive n))).1⟩
  bound xs := by have h := range xs.val;rw [xs.property] at h;exact h
  decode := by
    rintro ⟨xs,rfl⟩
    exact Subtype.ext (by simp [Nat.mod_eq_of_lt (range xs),restore])
  encode i lt := by simp only [Nat.mod_eq_of_lt lt];exact (unrank lt).2

end RCompress.Container.Tiles
