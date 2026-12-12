import RCompress.Formats.Zstd.Huffman.Header

namespace RCompress.Zstd.Huffman
open Wire

inductive Spells (a : Alphabet) : Bytes → Bits → Prop where
  | nil : Spells a [] []
  | cons {b : UInt8} {xs code rest} : a.shape b.toNat code → Spells a xs rest →
      Spells a (b :: xs) (code ++ rest)

def spell (a : Alphabet) (xs : Bytes) := xs.flatMap fun x => a.word x.toNat
def Supported (a : Alphabet) (xs : Bytes) := ∀ b ∈ xs, a.active b.toNat

def readSymbols (a : Alphabet) : Nat → Reader Bytes
  | 0, bs => some ([],bs)
  | n+1, bs => do
    let (x,r) ← a.parse bs
    if x < 256 then
      let (xs,tail) ← readSymbols a n r
      return (UInt8.ofNat x :: xs,tail)
    else none

variable {a : Alphabet} {xs ys : Bytes} {bs tail : Bits} {n : Nat}

theorem spelled_iff : Spells a xs bs ↔ Supported a xs ∧ bs = spell a xs := by
  constructor
  · intro ok
    induction ok with
    | nil => exact ⟨by simp [Supported], rfl⟩
    | cons head _ ih =>
      obtain ⟨active,rfl⟩ := a.encoding.mp head
      obtain ⟨valid,rfl⟩ := ih
      exact ⟨by simpa only [Supported,List.forall_mem_cons] using And.intro active valid,rfl⟩
  · rintro ⟨ok,rfl⟩
    induction xs with
    | nil => exact .nil
    | cons b xs ih =>
      exact .cons (a.encoding.mpr ⟨ok b (by simp),rfl⟩)
        (ih fun x hx => ok x (List.mem_cons_of_mem _ hx))

theorem symbols_sound (e : readSymbols a n bs = some (xs,tail)) :
    xs.length = n ∧ ∃ bits, Spells a xs bits ∧ bs = bits ++ tail := by
  induction n generalizing xs bs with
  | zero => cases e; exact ⟨rfl,_,.nil,rfl⟩
  | succ n ih =>
    rw [readSymbols] at e
    obtain ⟨⟨x,r⟩,head,more⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨_,code,rfl⟩ := (a.reading ..).mp head
    dsimp only at more
    split at more
    next fit =>
      obtain ⟨⟨_,_⟩,run,done⟩ := Option.bind_eq_some_iff.mp more
      cases done
      obtain ⟨len,_,sub,rfl⟩ := ih run
      refine ⟨by rw [List.length_cons,len],_,.cons ?_ sub,(List.append_assoc ..).symm⟩
      rwa [UInt8.toNat_ofNat',Nat.mod_eq_of_lt fit]
    next => contradiction

theorem Spells.read (ok : Spells a xs bs) (tail : Bits) :
    readSymbols a xs.length (bs ++ tail) = some (xs,tail) := by
  induction ok with
  | nil => rfl
  | @cons b xs code rest head _ ih =>
    have eq := (a.reading (code ++ (rest ++ tail)) b.toNat (rest ++ tail)).mpr ⟨code,head,rfl⟩
    have fit : b.toNat < 256 := b.toNat_lt
    simp [readSymbols,eq,fit,ih]

def Stream (a : Alphabet) (n : Nat) (out raw : Bytes) : Prop :=
  out.length = n ∧ ∃ bits, Spells a out bits ∧ raw = Reverse.finish bits

def readStream (a : Alphabet) (n : Nat) (raw : Bytes) : Option Bytes := do
  let bits ← Reverse.read raw
  let (xs,r) ← readSymbols a n bits
  if r = [] then some xs else none

theorem stream_exact : readStream a n xs = some ys ↔ Stream a n ys xs := by
  constructor
  · intro e
    obtain ⟨_,endMark,s⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨⟨_,_⟩,got,more⟩ := Option.bind_eq_some_iff.mp s
    obtain ⟨size,_,spec,rfl⟩ := symbols_sound got
    dsimp only at more
    split at more
    next h =>
      cases more
      rw [h,List.append_nil] at endMark
      exact ⟨size,_,spec,Reverse.read_iff.mp endMark⟩
    next => contradiction
  · rintro ⟨rfl,_,spec,rfl⟩
    have eq := spec.read []
    rw [List.append_nil] at eq
    simp [readStream, Reverse.read_finish, eq]

def writeStream (a : Alphabet) (xs : Bytes) := Reverse.finish (spell a xs)

theorem stream_roundtrip (ok : Supported a xs) :
    readStream a xs.length (writeStream a xs) = some xs :=
  stream_exact.mpr ⟨rfl,_,spelled_iff.mpr ⟨ok,rfl⟩,rfl⟩

def chunk (n : Nat) := (n+3)/4

theorem chunk_bounds (ok : 6 ≤ n) :
    3*chunk n ≤ n ∧ n - 3*chunk n ≤ chunk n := by
  unfold chunk
  omega

inductive Four (a : Alphabet) (n : Nat) : Bytes → Bytes → Prop where
  | streams {b1 b2 b3 s1 s2 s3 s4 x y z w : Bytes} :
    6 ≤ n → LEField 2 s1.length b1 → LEField 2 s2.length b2 → LEField 2 s3.length b3 →
    Stream a (chunk n) x s1 → Stream a (chunk n) y s2 → Stream a (chunk n) z s3 →
    Stream a (n-3*chunk n) w s4 →
    Four a n (x ++ y ++ z ++ w) (b1 ++ b2 ++ b3 ++ s1 ++ s2 ++ s3 ++ s4)

def readFour (a : Alphabet) (n : Nat) (xs : Bytes) : Option Bytes := do
  if n < 6 then none else
    let (n1,r) ← readLittle 2 xs
    let (n2,r) ← readLittle 2 r
    let (n3,r) ← readLittle 2 r
    let (s1,r) ← cut n1 r
    let (s2,r) ← cut n2 r
    let (s3,s4) ← cut n3 r
    let x ← readStream a (chunk n) s1
    let y ← readStream a (chunk n) s2
    let z ← readStream a (chunk n) s3
    let w ← readStream a (n-3*chunk n) s4
    return x ++ y ++ z ++ w

theorem four_exact : readFour a n xs = some ys ↔ Four a n ys xs := by
  constructor
  · intro e
    rw [readFour] at e
    split at e
    next => contradiction
    next len =>
      simp only [Option.bind_eq_bind, Option.bind_eq_some_iff, Prod.exists,
        readLittle_iff, cut_iff,stream_exact, Option.pure_def,Option.some.injEq] at e
      obtain ⟨_,_,⟨v1,rfl⟩,_,_,⟨v2,rfl⟩,_,_,⟨v3,rfl⟩,
        _,_,⟨rfl,rfl⟩,_,_,⟨rfl,rfl⟩,_,_,⟨rfl,rfl⟩,_,one,_,two,_,three,_,four,rfl⟩ := e
      have valid := Four.streams (Nat.le_of_not_gt len)
        (leField_iff.mpr ⟨v1,rfl⟩) (leField_iff.mpr ⟨v2,rfl⟩) (leField_iff.mpr ⟨v3,rfl⟩)
        one two three four
      simpa only [List.append_assoc] using valid
  · intro e
    cases e with
    | streams enough h1 h2 h3 one two three four =>
      obtain ⟨v1,rfl⟩ := leField_iff.mp h1
      obtain ⟨v2,rfl⟩ := leField_iff.mp h2
      obtain ⟨v3,rfl⟩ := leField_iff.mp h3
      have take (x r : Bytes) : cut x.length (x ++ r) = some (x,r) := cut_iff.mpr ⟨rfl,rfl⟩
      simp only [readFour, Nat.not_lt.mpr enough,↓reduceIte,List.append_assoc,readLittle_emit v1,
        readLittle_emit v2, readLittle_emit v3, Option.bind_eq_bind, Option.bind_some,
        take,stream_exact.mpr one,stream_exact.mpr two,stream_exact.mpr three,
        stream_exact.mpr four,Option.pure_def]

theorem Four.length (ok : Four a n ys xs) : ys.length = n := by
  cases ok with
  | streams enough _ _ _ x y z w =>
    have := chunk_bounds enough
    simp only [List.length_append,x.1,y.1,z.1,w.1]
    omega

end RCompress.Zstd.Huffman
