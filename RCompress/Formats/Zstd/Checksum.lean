import RCompress.Core.Bytes

/-!
XXH64 with seed zero for RFC 8878 frame content. Arithmetic is modulo
2^64. The independent grouping relation counts complete 32-byte stripes.
The streaming implementation buffers only the unconsumed suffix.
-/
namespace RCompress.Zstd.XXH

def p1 : UInt64 := 0x9E3779B185EBCA87
def p2 : UInt64 := 0xC2B2AE3D27D4EB4F
def p3 : UInt64 := 0x165667B19E3779F9
def p4 : UInt64 := 0x85EBCA77C2B2AE63
def p5 : UInt64 := 0x27D4EB2F165667C5

def rot (x k : UInt64) := (x <<< k) ||| (x >>> (64-k))

def load (xs : Bytes) := xs.foldr (fun b v => b.toUInt64 + 256*v) (0 : UInt64)

def mix (a b : UInt64) := rot (a+b*p2) 31 * p1

structure Lanes where
  a : UInt64
  b : UInt64
  c : UInt64
  d : UInt64
  deriving Repr, BEq

def base : Lanes := ⟨p1+p2,p2,0,0-p1⟩

def stripe (v : Lanes) (xs : Bytes) : Lanes :=
  ⟨mix v.a (load (xs.take 8)), mix v.b (load ((xs.drop 8).take 8)),
   mix v.c (load ((xs.drop 16).take 8)), mix v.d (load (xs.drop 24))⟩

def combine (v : Lanes) : UInt64 :=
  let sum := rot v.a 1 + rot v.b 7 + rot v.c 12 + rot v.d 18
  [v.a,v.b,v.c,v.d].foldl (fun a x => (a ^^^ mix 0 x) * p1 + p4) sum

def ending (acc : UInt64) (xs : Bytes) : UInt64 :=
  if 8 ≤ xs.length then
    let word := load (xs.take 8)
    ending (rot (acc ^^^ mix 0 word) 27 * p1 + p4) (xs.drop 8)
  else if 4 ≤ xs.length then
    let word := load (xs.take 4)
    ending (rot (acc ^^^ (word*p1)) 23 * p2 + p3) (xs.drop 4)
  else xs.foldl (fun a b => rot (a ^^^ (b.toUInt64 * p5)) 11 * p1) acc
termination_by xs.length
decreasing_by all_goals rw [List.length_drop]; omega

def avalanche (x : UInt64) :=
  let a := (x ^^^ (x >>> 33)) * p2
  let b := (a ^^^ (a >>> 29)) * p3
  b ^^^ (b >>> 32)

def finalize (n : Nat) (v : Lanes) (xs : Bytes) : UInt64 :=
  let sum := if n < 32 then p5 else combine v
  avalanche (ending (sum + UInt64.ofNat n) xs)

inductive Stripes : Bytes → Lanes → Prop where
  | nil : Stripes [] base
  | more {xs block : Bytes} {v} : Stripes xs v → block.length = 32 →
      Stripes (xs ++ block) (stripe v block)

def Digest (xs : Bytes) (hash : UInt64) : Prop :=
  ∃ front tail lanes, Stripes front lanes ∧ xs = front ++ tail ∧
    tail.length < 32 ∧ hash = finalize xs.length lanes tail

structure State where
  length : Nat
  lanes : Lanes
  tail : Bytes
  deriving Repr, BEq

def start : State := ⟨0,base,[]⟩

def push (s : State) (b : UInt8) :=
  let tail := s.tail ++ [b]
  if tail.length = 32 then State.mk (s.length+1) (stripe s.lanes tail) []
  else State.mk (s.length+1) s.lanes tail

def feed (s : State) (xs : Bytes) := xs.foldl push s
def result (s : State) := finalize s.length s.lanes s.tail
def hash (xs : Bytes) := result (feed start xs)
def checksum (xs : Bytes) : Nat := (hash xs).toUInt32.toNat

def Valid (s : State) (xs : Bytes) :=
  ∃ front, Stripes front s.lanes ∧ xs = front ++ s.tail ∧
    s.tail.length < 32 ∧ s.length = xs.length

theorem feed_append (s : State) (xs ys : Bytes) :
    feed s (xs ++ ys) = feed (feed s xs) ys := List.foldl_append

theorem Valid.push_byte {s : State} {xs : Bytes} (ok : Valid s xs) (b : UInt8) :
    Valid (push s b) (xs ++ [b]) := by
  obtain ⟨front,steps,rfl,lt,size⟩ := ok
  rw [push]
  split
  next full =>
    exact ⟨_,.more steps full,by simp,by simp,by simp [size,Nat.add_assoc]⟩
  next partialBlock =>
    refine ⟨_,steps,List.append_assoc ..,?_,by simp [size,Nat.add_assoc]⟩
    simp only [List.length_append,List.length_singleton] at *
    omega

theorem Valid.continue_feed {s : State} {xs : Bytes} (ok : Valid s xs) (ys : Bytes) :
    Valid (feed s ys) (xs ++ ys) := by
  induction ys generalizing s xs with
  | nil => simpa [feed] using ok
  | cons y ys ih => simpa [feed] using ih (ok.push_byte y)

theorem seeded (xs : Bytes) : Valid (feed start xs) xs :=
  (show Valid start [] from ⟨[],.nil,rfl,by decide,rfl⟩).continue_feed xs

theorem tail_bound (xs : Bytes) : (feed start xs).tail.length ≤ 31 := by
  obtain ⟨_,_,_,lt,_⟩ := seeded xs
  omega

theorem hash_spec (xs : Bytes) : Digest xs (hash xs) := by
  obtain ⟨_,ok,e,lt,len⟩ := seeded xs
  exact ⟨_,_,_,ok,e,lt,by rw [hash,result,len]⟩

theorem Stripes.multiple {xs v} (ok : Stripes xs v) : xs.length % 32 = 0 := by
  induction ok with
  | nil => rfl
  | more _ len ih => rw [List.length_append,len]; omega

theorem Stripes.unique {xs v w} (left : Stripes xs v) (right : Stripes xs w) : v = w := by
  induction left generalizing w with
  | nil =>
    generalize e : ([] : Bytes) = ys at right
    cases right with
    | nil => rfl
    | more _ len => have := congrArg List.length e; rw [List.length_append,len] at this; simp at this
  | @more xs block a prior len ih =>
    generalize e : xs ++ block = ys at right
    cases right with
    | nil => simp [List.append_eq_nil_iff] at e; simp [e.2] at len
    | more rest size =>
      have eq := congrArg List.length e
      simp only [List.length_append] at eq
      obtain ⟨rfl,rfl⟩ := List.append_inj e (by omega)
      rw [ih rest]

theorem digest_iff {xs : Bytes} {v : UInt64} : Digest xs v ↔ hash xs = v := by
  constructor
  · rintro ⟨a,b,lanes,spec,eq,lt,rfl⟩
    obtain ⟨c,d,w,run,eq',short,out⟩ := hash_spec xs
    have := spec.multiple
    have := run.multiple
    have same := congrArg List.length (eq.symm.trans eq')
    simp only [List.length_append] at same
    obtain ⟨rfl,rfl⟩ := List.append_inj (eq.symm.trans eq') (by omega)
    rw [out,spec.unique run]
  · rintro rfl
    exact hash_spec _

end RCompress.Zstd.XXH
