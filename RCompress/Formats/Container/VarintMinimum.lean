import RCompress.Core.Numbering
import RCompress.Formats.Container.VarintFeed

namespace RCompress.Wire.Varint.Stream

/-- Number of high words of length strictly below the argument. -/
def count : Nat → Nat
  | 0 => 0
  | n+1 => 1 + 128 * count n

/-- Allocate index zero to the empty prefix. The first transmitted
    digit occupies the low positions of index minus one. -/
def rank : Bytes → Nat
  | [] => 0
  | b::bs => 1 + (b.toNat-128) + 128*rank bs

def restore : Nat → Bytes
  | 0 => []
  | i+1 => UInt8.ofNat (128+i%128) :: restore (i/128)
termination_by n => n
decreasing_by omega

abbrev State := {a : Bytes // Pending a}

end RCompress.Wire.Varint.Stream

namespace RCompress.Wire.Varint.Stream

variable {a : Bytes} {k i : Nat}

theorem block_size (k : Nat) : count (k+1) = count k + 128^k := by
  induction k with
  | zero => decide
  | succ k ih => rw [count,ih,Nat.mul_add,Nat.pow_succ',← Nat.add_assoc,← count,ih]

theorem affine (a : Bytes) : rank a = count a.length + value a 0 := by
  induction a with
  | nil => rfl
  | cons b bs ih =>
    rw [rank,ih,List.length_cons,count,value,Nat.mul_add]
    omega

theorem interval (a : Bytes) :
    count a.length ≤ rank a ∧ rank a < count (a.length+1) := by
  rw [affine,block_size]
  exact ⟨Nat.le_add_right ..,Nat.add_lt_add_left (bound a) _⟩

theorem room (len : a.length < k) : rank a < count k := by
  induction k generalizing a with
  | zero => omega
  | succ k ih =>
    cases a with
    | nil => rw [rank,count];omega
    | cons b bs =>
      have lt := ih (a := bs) (by simpa using len)
      have := b.toNat_lt
      rw [rank,count]
      omega

theorem restore_ok (hi : High a) : restore (rank a) = a := by
  induction a with
  | nil => rw [rank,restore]
  | cons b bs ih =>
    obtain ⟨hb,hs⟩ := List.forall_mem_cons.mp hi
    have := b.toNat_lt
    rw [rank,show 1+(b.toNat-128)+128*rank bs = b.toNat-128+128*rank bs+1 by omega,
      restore,Nat.add_mul_mod_self_left,Nat.mod_eq_of_lt (by omega),
      Nat.add_mul_div_left _ _ (by decide),Nat.div_eq_of_lt (by omega),Nat.zero_add,
      ih hs,show 128+(b.toNat-128) = b.toNat by omega,UInt8.ofNat_toNat]

theorem inverse (small : i < count k) :
    High (restore i) ∧ (restore i).length < k ∧ rank (restore i) = i := by
  induction k generalizing i with
  | zero => simp [count] at small
  | succ k ih =>
    cases i with
    | zero => rw [restore];simp [High,rank]
    | succ i =>
      rw [count] at small
      obtain ⟨hi,len,eq⟩ := ih (i := i/128) (by omega)
      rw [restore]
      have digit : (UInt8.ofNat (128+i%128)).toNat = 128+i%128 := by
        rw [UInt8.toNat_ofNat',Nat.mod_eq_of_lt (by omega)]
      refine ⟨List.forall_mem_cons.mpr ⟨?_,hi⟩,Nat.succ_lt_succ len,?_⟩
      · rw [digit];omega
      · rw [rank,eq,digit];omega

def recover (i : Nat) : State :=
  if h : i < count 9 then ⟨restore i,(inverse h).1,(inverse h).2.1⟩ else ⟨[],by simp [Pending,High]⟩

def numbers : Numbering State where
  count := count 9
  positive := by decide
  rank x := rank x.val
  unrank := recover
  bound x := room x.property.2
  decode x := by
    apply Subtype.ext
    simp [recover,room x.property.2,restore_ok x.property.1]
  encode i lt := by simp [recover,lt,(inverse lt).2.2]

end RCompress.Wire.Varint.Stream

namespace RCompress.Wire.Varint.Stream

variable {a b : Bytes}

/-- Append the same single low byte. The top one bit of the result
    carries the original length, even after leading high zero groups. -/
def witness (a : Bytes) : Nat := value a 1

theorem witness_band (a : Bytes) :
    128^a.length ≤ witness a ∧ witness a < 2*128^a.length := by
  rw [witness,shift,Nat.mul_one]
  have := bound a
  omega

theorem witness_inj (ha : High a) (hb : High b) (same : witness a = witness b) : a = b := by
  induction a generalizing b with
  | nil =>
    cases b with
    | nil => rfl
    | cons s bs =>
      have := (witness_band bs).1
      have p : 0 < 128^bs.length := Nat.pow_pos (by decide)
      change 1 = s.toNat-128 + 128*witness bs at same
      omega
  | cons s xs ih =>
    cases b with
    | nil =>
      have := (witness_band xs).1
      have p : 0 < 128^xs.length := Nat.pow_pos (by decide)
      change s.toNat-128 + 128*witness xs = 1 at same
      omega
    | cons t ys =>
      obtain ⟨hs,hx⟩ := List.forall_mem_cons.mp ha
      obtain ⟨ht,hy⟩ := List.forall_mem_cons.mp hb
      obtain ⟨rfl,eq⟩ := digit hs ht (m := witness xs) (n := witness ys) same
      rw [ih hx hy eq]

def observe (a tail : Bytes) : Option Nat := (field.run (a++tail)).map Prod.fst

theorem reveal (ok : Pending a) : observe a [1] = some (witness a) := by
  have stop : field.accepts (witness a) (a++[1]) :=
    ⟨(stopped ok.1 (s := 1) (by decide)).mpr ⟨rfl,rfl⟩,by simp;have := ok.2;omega⟩
  have hit := ByteGrammar.emit stop []
  rw [List.append_nil] at hit
  rw [observe,hit];rfl

theorem distinguish (ok : Pending a) (more : Pending b) :
    (∀ tail, observe a tail = observe b tail) ↔ a = b := by
  constructor
  · intro all
    have eq := all [1]
    rw [reveal ok,reveal more] at eq
    exact witness_inj ok.1 more.1 (Option.some.inj eq)
  · rintro rfl _;rfl

end RCompress.Wire.Varint.Stream

namespace RCompress.Wire.Varint.Stream

/-- Closed, deterministic pending state. No partial return, retained
    input, absolute offset or other history is available to resume. -/
def Possible (α : Type) :=
  ∃ (save : State → α) (resume : α → Bytes → Option Nat),
    ∀ (a : State) tail, resume (save a) tail = observe a.val tail

theorem exact {α : Type} (q : Numbering α) : Possible α ↔ count 9 ≤ q.count := by
  constructor
  · rintro ⟨save,resume,law⟩
    refine numbers.minimum (fun a => q.rank (save a)) ?_ _ (fun a => q.bound _)
    intro x y eq
    have e := congrArg q.unrank eq
    rw [q.decode,q.decode] at e
    apply Subtype.ext
    apply (distinguish x.property y.property).mp
    intro tail
    rw [← law,← law,e]
  · intro fits
    refine ⟨fun a => q.unrank (numbers.rank a),
      fun z tail => observe (numbers.unrank (q.rank z)).val tail,?_⟩
    intro a tail
    dsimp only
    rw [q.encode _ (Nat.lt_of_lt_of_le (numbers.bound a) fits),numbers.decode]

theorem capacity : count 9 = 72624976668147841 := by decide +kernel

theorem width (n : Nat) : Possible (BitVec n) ↔ 57 ≤ n := by
  rw [exact (Numbering.word n)]
  change count 9 ≤ 2^n ↔ _
  constructor
  · intro h
    by_cases small : n ≤ 56
    · have := Nat.pow_le_pow_right (by decide : 0 < 2) small
      rw [capacity] at h;omega
    · omega
  · intro h
    exact Nat.le_trans (by decide : count 9 ≤ 2^57) (Nat.pow_le_pow_right (by decide) h)

/-- The raw spelling can also be recovered from 57 bits. -/
def checkpoint (a : State) := BitVec.ofNat 57 (rank a.val)

theorem decode (a : State) : recover (checkpoint a).toNat = a := by
  have fit := Nat.lt_of_lt_of_le (room a.property.2) (by decide : count 9 ≤ 2^57)
  rw [checkpoint,BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit]
  exact numbers.decode a

end RCompress.Wire.Varint.Stream

namespace RCompress.Wire.Varint.Stream.RangeTest

def indices (k : Nat) : List Nat :=
  let scale := 128^k
  let offsets := if k ≤ 2 then List.range scale else
    [0,1,127,128,scale/2-1,scale/2,scale-2,scale-1] ++
      (List.range 4096).map (fun i => (i * 1234567891234567 + scale/5)%scale)
  offsets.map (count k + ·)

def verify (k i : Nat) : Bool :=
  let s := recover i
  let v := s.val
  let num := witness v
  v.length == k && rank v == i && (checkpoint s).toNat == i &&
    scanner.feed scanner.start v == (.need v,[]) &&
    observe v [1] == some num && observe v [0] == some (i-count k) &&
    num == 128^k + (i-count k)

end RCompress.Wire.Varint.Stream.RangeTest
