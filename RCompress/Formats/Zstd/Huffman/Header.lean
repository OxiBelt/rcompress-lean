import RCompress.Formats.Zstd.Huffman.Dual
import RCompress.Formats.Zstd.Huffman.Weights

namespace RCompress.Zstd.Huffman
open Wire FSE PrefixCode

def nibbles (bs : Bytes) : List Nat := bs.flatMap fun x => [x.toNat / 16,x.toNat % 16]

def putNibbles : List Nat → Bytes
  | [] => []
  | [x] => [UInt8.ofNat (16*x)]
  | x :: y :: xs => UInt8.ofNat (16*x+y) :: putNibbles xs

theorem nibble_count (ws : List Nat) :
    (putNibbles ws).length = (ws.length+1)/2 := by
  induction ws using putNibbles.induct with
  | case1 | case2 => simp [putNibbles]
  | case3 x y xs ih =>
    simp only [putNibbles,List.length_cons]
    omega

theorem nibble_roundtrip (ws : List Nat) (bound : ∀ x ∈ ws, x < 16) :
    (nibbles (putNibbles ws)).take ws.length = ws := by
  induction ws using putNibbles.induct with
  | case1 => rfl
  | case2 x =>
    have hx := bound x (by simp)
    simp [putNibbles,nibbles,UInt8.toNat_ofNat']
    omega
  | case3 x y xs ih =>
    have hx := bound x (by simp)
    have hy := bound y (by simp)
    have tail := ih fun z h => bound z (by simp [h])
    simp only [putNibbles,List.length_cons]
    unfold nibbles at *
    simp only [List.flatMap_cons, List.cons_append,List.nil_append,List.take_succ_cons,tail,
      UInt8.toNat_ofNat']
    congr 1
    · omega
    · congr 1
      omega

inductive WeightSpec : List Nat → Bytes → Prop where
  | direct {n : Nat} {tag packed : Bytes} : 128 ≤ n → LEField 1 n tag →
    packed.length = (n-127+1)/2 →
    WeightSpec ((nibbles packed).take (n-127)) (tag ++ packed)
  | compressed {n : Nat} {tag header body : Bytes} {desc : Description} {ws : List Nat} : n < 128 → LEField 1 n tag →
    (header ++ body).length = n → DescriptionSpec 6 12 desc header →
    DuoPayload (build desc.log desc.weights) ws body →
    WeightSpec ws (tag ++ (header ++ body))

def readWeights (xs : Bytes) : Option (List Nat × Bytes) := do
  let (n,r) ← readLittle 1 xs
  if 128 ≤ n then
    let (packed,rest) ← cut ((n-127+1)/2) r
    return ((nibbles packed).take (n-127),rest)
  else
    let (data,rest) ← cut n r
    let (desc,body) ← readDescription 6 12 data
    let ws ← readDuo (build desc.log desc.weights) body
    return (ws,rest)

variable {xs tail : Bytes} {ws : List Nat}

theorem WeightSpec.read (spec : WeightSpec ws xs) (tail : Bytes) :
    readWeights (xs ++ tail) = some (ws,tail) := by
  cases spec with
  | @direct n tag packed lo field size =>
    obtain ⟨fit,rfl⟩ := leField_iff.mp field
    have payload := (cut_iff (bs := packed ++ tail) (tail := tail)).mpr ⟨size,rfl⟩
    simp [readWeights,readLittle_emit fit,lo,payload]
  | @compressed n tag header body desc weights hi field size dist duo =>
    obtain ⟨fit,rfl⟩ := leField_iff.mp field
    have payload := (cut_iff (bs := (header ++ body) ++ tail) (tail := tail)).mpr ⟨size,rfl⟩
    rw [List.append_assoc]
    simp only [readWeights,readLittle_emit fit,Option.bind_eq_bind,Option.bind_some,
      Nat.not_le_of_lt hi,↓reduceIte,payload,dist.read,duo_iff.mpr duo,Option.pure_def]

theorem weights_iff : readWeights xs = some (ws,tail) ↔
    ∃ front, WeightSpec ws front ∧ xs = front ++ tail := by
  constructor
  · intro e
    obtain ⟨⟨n,r⟩,f,step⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨fit,rfl⟩ := readLittle_iff.mp f
    dsimp only at step
    split at step
    next lo =>
      obtain ⟨⟨_,_⟩,got,done⟩ := Option.bind_eq_some_iff.mp step
      obtain ⟨len,rfl⟩ := cut_iff.mp got
      simp only [Option.pure_def,Option.some.injEq,Prod.mk.injEq] at done
      obtain ⟨rfl,rfl⟩ := done
      exact ⟨_,.direct lo (leField_iff.mpr ⟨fit,rfl⟩) len,(List.append_assoc ..).symm⟩
    next hi =>
      obtain ⟨⟨_,_⟩,got,rest⟩ := Option.bind_eq_some_iff.mp step
      obtain ⟨len,rfl⟩ := cut_iff.mp got
      obtain ⟨⟨_,_⟩,tab,follow⟩ := Option.bind_eq_some_iff.mp rest
      obtain ⟨_,h,rfl⟩ := description_iff.mp tab
      obtain ⟨_,payload,done⟩ := Option.bind_eq_some_iff.mp follow
      cases done
      exact ⟨_,.compressed (by omega) (leField_iff.mpr ⟨fit,rfl⟩) len h
        (duo_iff.mp payload),(List.append_assoc ..).symm⟩
  · rintro ⟨_,h,rfl⟩
    exact h.read _

def directWeights (ws : List Nat) := little 1 (127+ws.length) ++ putNibbles ws

theorem direct_spec (pos : 0 < ws.length) (size : ws.length ≤ 128)
    (valid : ∀ x ∈ ws, x < 16) : WeightSpec ws (directWeights ws) := by
  have spec := WeightSpec.direct (n := 127+ws.length) (packed := putNibbles ws)
    (by omega) (leField_iff.mpr ⟨by omega,rfl⟩) (by rw [nibble_count]; omega)
  rw [Nat.add_sub_cancel_left,nibble_roundtrip ws valid] at spec
  exact spec

structure Book where
  widths : List Nat
  depth : Nat
  ok : Fits widths depth

def Book.alphabet (b : Book) := fastBook .longerFirst b.widths b.ok

def BookSpec (b : Book) (bytes : Bytes) :=
  ∃ explicit, WeightSpec explicit bytes ∧ Complete explicit b.widths b.depth

def readBook (xs : Bytes) : Option (Book × Bytes) := do
  let (ws,r) ← readWeights xs
  let (widths,depth) ← finish ws
  if h : Fits widths depth then some (⟨widths,depth,h⟩,r) else none

theorem book_iff {book : Book} : readBook xs = some (book,tail) ↔
    ∃ front, BookSpec book front ∧ xs = front ++ tail := by
  constructor
  · intro e
    obtain ⟨⟨_,_⟩,read,next⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨front,raw,rfl⟩ := weights_iff.mp read
    obtain ⟨⟨_,_⟩,complete,result⟩ := Option.bind_eq_some_iff.mp next
    dsimp only at result
    split at result
    · cases result
      exact ⟨front,⟨_,raw,finish_iff.mp complete⟩,rfl⟩
    · contradiction
  · rintro ⟨_,⟨explicit,raw,valid⟩,rfl⟩
    simp only [readBook,raw.read,Option.bind_eq_bind,Option.bind_some,finish_iff.mpr valid,
      dite_eq_left book.ok]

end RCompress.Zstd.Huffman
