import RCompress.Core.Tail

namespace RCompress.Zstd.Literals
open Wire

structure Header where
  kind : Nat
  size : Nat
  packed : Nat
  four : Bool
  deriving Repr, DecidableEq, BEq

def raw (kind n : Nat) : Header := ⟨kind,n,if kind = 1 then 1 else n,false⟩

def extent (format : Nat) : Nat := if format < 2 then 10 else if format = 2 then 14 else 18

/-- The one-byte raw format shares a bit with the size. Four-stream
    compressed formats require the lower bounds of erratum 7297. -/
inductive BitsSpec : Header → Bits → Prop where
  | small {k n} : k < 2 → n < 32 → BitsSpec (raw k n) (low 2 k ++ [false] ++ low 5 n)
  | medium {k n} : k < 2 → n < 4096 → BitsSpec (raw k n) (low 2 k ++ [true,false] ++ low 12 n)
  | large {k n} : k < 2 → n < 1048576 → BitsSpec (raw k n) (low 2 k ++ [true,true] ++ low 20 n)
  | coded {k n m f} : 2 ≤ k → k < 4 → f < 4 → n < 2^extent f → m < 2^extent f →
    (f = 0 ∨ (6 ≤ n ∧ 6 ≤ m)) →
    BitsSpec ⟨k,n,m,decide (f ≠ 0)⟩ (low 2 k ++ low 2 f ++ low (extent f) n ++ low (extent f) m)

def bitsHeader (bs : Bits) : Option (Header × Bits) := do
  let (k,r) ← readLow 2 bs
  if k < 2 then
    match r with
    | false :: tail => do
      let (n,rest) ← readLow 5 tail
      return (raw k n,rest)
    | true :: false :: tail => do
      let (n,rest) ← readLow 12 tail
      return (raw k n,rest)
    | true :: true :: tail => do
      let (n,rest) ← readLow 20 tail
      return (raw k n,rest)
    | _ => none
  else
    let (f,r) ← readLow 2 r
    let (n,r) ← readLow (extent f) r
    let (m,r) ← readLow (extent f) r
    if f = 0 ∨ (6 ≤ n ∧ 6 ≤ m) then some (⟨k,n,m,decide (f ≠ 0)⟩,r)
    else none

variable {h : Header} {bits rest : Bits} {xs tail : Bytes}

theorem BitsSpec.bound (spec : BitsSpec h bits) :
    bits.length % 8 = 0 ∧ 8 ≤ bits.length ∧ bits.length ≤ 40 := by
  cases spec with
  | coded =>
    simp only [List.length_append,low_length,extent]
    split <;> first | omega | (split <;> omega)
  | _ => simp

theorem BitsSpec.read (spec : BitsSpec h bits) (rest : Bits) :
    bitsHeader (bits ++ rest) = some (h,rest) := by
  cases spec with
  | @small k n lt size =>
    have fit : k < 2^2 := by omega
    have ok : n < 2^5 := size
    simp [bitsHeader,readLow_emit fit,lt,readLow_emit ok]
  | @medium k n lt size =>
    have fit : k < 2^2 := by omega
    have ok : n < 2^12 := size
    simp [bitsHeader,readLow_emit fit,lt,readLow_emit ok]
  | @large k n lt size =>
    have fit : k < 2^2 := by omega
    have ok : n < 2^20 := size
    simp [bitsHeader,readLow_emit fit,lt,readLow_emit ok]
  | @coded k n m f lo hi shape plain compressed bound =>
    have fit : k < 2^2 := hi
    have form : f < 2^2 := shape
    simp only [bitsHeader,List.append_assoc,readLow_emit fit,Option.bind_eq_bind,Option.bind_some,
      Nat.not_lt.mpr lo,↓reduceIte,readLow_emit form,readLow_emit plain,readLow_emit compressed,bound]

theorem bits_iff : bitsHeader bits = some (h,rest) ↔
    ∃ front, BitsSpec h front ∧ bits = front ++ rest := by
  constructor
  · intro e
    obtain ⟨⟨k,r⟩,first,run⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨fit,rfl⟩ := readLow_iff.mp first
    dsimp only at run
    split at run
    next lt =>
      split at run
      · obtain ⟨⟨n,_⟩,head,done⟩ := Option.bind_eq_some_iff.mp run
        obtain ⟨ok,rfl⟩ := readLow_iff.mp head
        cases done
        exact ⟨_,.small lt ok,by simp⟩
      · obtain ⟨⟨n,_⟩,head,done⟩ := Option.bind_eq_some_iff.mp run
        obtain ⟨ok,rfl⟩ := readLow_iff.mp head
        cases done
        exact ⟨_,.medium lt ok,by simp⟩
      · obtain ⟨⟨n,_⟩,head,done⟩ := Option.bind_eq_some_iff.mp run
        obtain ⟨ok,rfl⟩ := readLow_iff.mp head
        cases done
        exact ⟨_,.large lt ok,by simp⟩
      · contradiction
    next high =>
      obtain ⟨⟨f,_⟩,form,u⟩ := Option.bind_eq_some_iff.mp run
      obtain ⟨⟨n,_⟩,size,v⟩ := Option.bind_eq_some_iff.mp u
      obtain ⟨⟨m,_⟩,length,done⟩ := Option.bind_eq_some_iff.mp v
      dsimp only at size length
      obtain ⟨fl,rfl⟩ := readLow_iff.mp form
      obtain ⟨nl,rfl⟩ := readLow_iff.mp size
      obtain ⟨ml,rfl⟩ := readLow_iff.mp length
      dsimp only at done
      split at done
      next bound =>
        cases done
        exact ⟨_,.coded (Nat.le_of_not_gt high) fit fl nl ml bound,by simp⟩
      next => contradiction
  · rintro ⟨_,spec,rfl⟩
    exact spec.read _

def HeaderSpec (h : Header) (xs : Bytes) := BitsSpec h (unpack xs)

def readHeader (xs : Bytes) : Option (Header × Bytes) := do
  let (h,r) ← bitsHeader (unpack (xs.take 5))
  return (h,groups r ++ xs.drop 5)

theorem full_header_iff :
    (do let (h,r) ← bitsHeader (unpack xs); pure (h, groups r)) = some (h,tail) ↔
      ∃ front, HeaderSpec h front ∧ xs = front ++ tail := by
  constructor
  · intro e
    obtain ⟨⟨_,r⟩,got,done⟩ := Option.bind_eq_some_iff.mp e
    cases done
    obtain ⟨b,hb,eq⟩ := bits_iff.mp got
    have align := hb.bound.1
    have len := congrArg List.length eq
    rw [unpack_length,List.length_append] at len
    exact ⟨pack b,by rw [HeaderSpec,unpack_pack,align_already align]; exact hb,
      split_at_boundary eq (by omega)⟩
  · rintro ⟨front,spec,rfl⟩
    unfold HeaderSpec at spec
    simp [unpack_append,spec.read,groups_unpack]

theorem header_iff :
    readHeader xs = some (h,tail) ↔
      ∃ front, HeaderSpec h front ∧ xs = front ++ tail := by
  constructor
  · intro e
    obtain ⟨⟨hh,r⟩,got,done⟩ := Option.bind_eq_some_iff.mp e
    cases done
    have back : (do let (x,b) ← bitsHeader (unpack (xs.take 5)); pure (x,groups b)) =
        some (h,groups r) := by simp [got]
    obtain ⟨a,valid,eq⟩ := full_header_iff.mp back
    refine ⟨a,valid,?_⟩
    rw [← List.append_assoc,← eq,List.take_append_drop]
  · rintro ⟨a,spec,rfl⟩
    have cap := spec.bound.2.2
    rw [unpack_length] at cap
    have pre : (a ++ tail).take 5 = a ++ tail.take (5-a.length) := by
      rw [List.take_append,List.take_of_length_le (by omega)]
    have more : (a ++ tail).drop 5 = tail.drop (5-a.length) := by
      rw [List.drop_append,List.drop_eq_nil_of_le (by omega),List.nil_append]
    unfold HeaderSpec at spec
    simp [readHeader,pre,more,unpack_append,spec.read,groups_unpack]

end RCompress.Zstd.Literals
