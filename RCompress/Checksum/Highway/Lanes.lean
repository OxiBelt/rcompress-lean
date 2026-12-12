import RCompress.Core.Bytes
import RCompress.Core.Reservoir

/-! Independent word equations for the frozen HighwayHash-256
    interoperability profile. All key material is supplied explicitly.
    See Research/Highway.md for version, constants and vector sources. -/
namespace RCompress.Highway
open Wire

abbrev Word := BitVec 64

structure Pair where
  low : Word
  high : Word
  deriving DecidableEq, BEq, Repr, Inhabited

structure Lanes where
  a : Word
  b : Word
  c : Word
  d : Word
  deriving DecidableEq, BEq, Repr, Inhabited

def Lanes.left (v : Lanes) : Pair := ⟨v.a,v.b⟩
def Lanes.right (v : Lanes) : Pair := ⟨v.c,v.d⟩
def join (x y : Pair) : Lanes := ⟨x.low,x.high,y.low,y.high⟩

def Lanes.map (f : Word → Word) (u : Lanes) : Lanes := ⟨f u.a,f u.b,f u.c,f u.d⟩
def Lanes.both (f : Word → Word → Word) (u v : Lanes) : Lanes :=
  ⟨f u.a v.a,f u.b v.b,f u.c v.c,f u.d v.d⟩

instance : Add Lanes := ⟨Lanes.both (· + ·)⟩
instance : HXor Lanes Lanes Lanes := ⟨Lanes.both (· ^^^ ·)⟩

def number : Bytes → Nat
  | [] => 0
  | b::xs => b.toNat + 256*number xs

theorem number_eq (xs : Bytes) : number xs = value (unpack xs) := by
  induction xs with
  | nil => rfl
  | cons b bs ih =>
    rw [number,ih,unpack_cons,value_append,octet_length,octet_value]

def load (xs : Bytes) : Word := BitVec.ofNat 64 (number xs)
def store (word : Word) := little 8 word.toNat

theorem load_store (v : Word) : load (store v) = v := by
  rw [load,number_eq,store,unpack_little,value_low v.isLt]
  simp

theorem store_load {xs : Bytes} (len : xs.length = 8) : store (load xs) = xs := by
  have h : LEField 8 (number xs) xs := ⟨len,(number_eq _).symm⟩
  obtain ⟨bound,eq⟩ := leField_iff.mp h
  rw [store,load,BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound,← eq]

def readPair (xs : Bytes) : Pair := ⟨load (xs.take 8),load ((xs.drop 8).take 8)⟩

def packet (xs : Bytes) := join (readPair xs) (readPair (xs.drop 16))

def bytes (v : Lanes) := store v.a ++ (store v.b ++ (store v.c ++ store v.d))

theorem bytes_size (v : Lanes) : (bytes v).length = 32 := by simp [bytes,store]

theorem read_two (a b : Word) (r : Bytes) :
    readPair (store a ++ (store b ++ r)) = ⟨a,b⟩ := by
  have len (z : Word) : (store z).length = 8 := little_length ..
  have take (z : Word) (tail : Bytes) : (store z ++ tail).take 8 = store z := by
    conv => lhs; arg 1; rw [← len z]
    exact List.take_left
  have drop (z : Word) (tail : Bytes) : (store z ++ tail).drop 8 = tail := by
    conv => lhs; arg 1; rw [← len z]
    exact List.drop_left
  rw [readPair,take,drop,take,load_store,load_store]

theorem packet_bytes (v : Lanes) : packet (bytes v) = v := by
  have drop : (bytes v).drop 16 = store v.c ++ store v.d := by
    rw [bytes,← List.append_assoc]
    have size : (store v.a ++ store v.b).length = 16 := by simp [store]
    rw [← size,List.drop_left]
  rw [packet,drop,bytes,read_two]
  have endPair := read_two v.c v.d []
  rw [List.append_nil] at endPair
  rw [endPair]
  rfl

/-- Little-endian byte choices for the 128-bit mixing permutation. -/
def select (p : Pair) (i : Nat) : BitVec 8 :=
  (p.high ++ p.low).extractLsb' (8*i) 8

def gather (p : Pair) (a b c d e f g h : Nat) : Word :=
  select p h ++ select p g ++ select p f ++ select p e ++
    select p d ++ select p c ++ select p b ++ select p a

def zipper (p : Pair) : Pair :=
  ⟨gather p 3 12 2 5 14 1 15 0,gather p 11 4 10 13 9 6 8 7⟩

theorem permutation : List.Perm ([3,12,2,5,14,1,15,0,11,4,10,13,9,6,8,7] : List Nat)
    (List.range 16) := List.isPerm_iff.mp (by decide +kernel)

def shuffle (x : Lanes) := join (zipper x.left) (zipper x.right)
def halves (w : Word) := w.rotateLeft 32

def permutationRound (x : Lanes) : Lanes :=
  ⟨halves x.c,halves x.d,halves x.a,halves x.b⟩

def multiply (a b : Word) := (a &&& 0xffffffff) * (b >>> 32)

structure State where
  x : Lanes
  y : Lanes
  u : Lanes
  v : Lanes
  deriving DecidableEq, BEq, Repr

def first : Lanes :=
  ⟨0xdbe6d5d5fe4cce2f,0xa4093822299f31d0,0x13198a2e03707344,0x243f6a8885a308d3⟩
def second : Lanes :=
  ⟨0x3bd39e10cb0ef593,0xc0acf169b5f18a8c,0xbe5466cf34e90c6c,0x452821e638d01377⟩

def init (key : Lanes) : State :=
  ⟨first ^^^ key,second ^^^ key.map halves,first,second⟩

def update (s : State) (p : Lanes) : State :=
  let y := s.y + p + s.u
  let x := s.x + s.v
  let nextX := x + shuffle y
  ⟨nextX,y + shuffle nextX,s.u ^^^ y.both multiply s.x,s.v ^^^ x.both multiply y⟩

def mix : Nat → State → State
  | 0,s => s
  | k+1,s => mix k (update s (permutationRound s.x))

end RCompress.Highway
