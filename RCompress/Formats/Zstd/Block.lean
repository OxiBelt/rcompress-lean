import RCompress.Formats.Zstd.Header

namespace RCompress.Zstd

open Wire

def blockLimit (window : Nat) := min window 131072

structure Block where
  last : Bool
  kind : Nat
  size : Nat
  payload : Bytes
  deriving Repr, DecidableEq, BEq

namespace Block

def extent (kind size : Nat) := if kind = 1 then 1 else size

def Valid (w : Nat) (b : Block) :=
  b.kind < 3 ∧ b.size ≤ blockLimit w ∧ b.payload.length = extent b.kind b.size ∧
  b.payload.length ≤ blockLimit w

def word (b : Block) := 8*b.size + 2*b.kind + b.last.toNat

def bytes (b : Block) := little 3 b.word ++ b.payload

def Shape (w : Nat) (b : Block) (xs : Bytes) :=
  Valid w b ∧ ∃ tag, LEField 3 b.word tag ∧ xs = tag ++ b.payload

def read (w : Nat) (bs : Bytes) : Option (Block × Bytes) := do
  let (x, rest) ← readLittle 3 bs
  let kind := x / 2 % 4
  let size := x / 8
  let len := extent kind size
  if kind < 3 ∧ size ≤ blockLimit w ∧ len ≤ blockLimit w then
    let (data, tail) ← cut len rest
    return (⟨decide (x%2 = 1), kind, size, data⟩, tail)
  else none

variable {b : Block} {w : Nat} {xs tail : Bytes}

theorem header (ok : Valid w b) :
    b.word < 2^(8*3) ∧ decide (b.word%2 = 1) = b.last ∧
    b.word/2%4 = b.kind ∧ b.word/8 = b.size := by
  obtain ⟨f,k,n,p⟩ := b
  have kind := ok.1
  have size := ok.2.1
  unfold blockLimit at size
  cases f <;> simp only [decide_eq_false_iff_not,decide_eq_true_eq] <;>
    simp [word] at * <;> omega

theorem shape_iff : Shape w b xs ↔ Valid w b ∧ xs = b.bytes := by
  unfold Shape
  simp only [leField_iff]
  constructor
  · rintro ⟨v, _, ⟨_,rfl⟩,rfl⟩
    exact ⟨v,rfl⟩
  · rintro ⟨v,rfl⟩
    exact ⟨v,_,⟨(header v).1,rfl⟩,rfl⟩

theorem read_emit (ok : Valid w b) (tail : Bytes) :
    read w (b.bytes ++ tail) = some (b,tail) := by
  obtain ⟨fit,f,k,s⟩ := header ok
  have take := (cut_iff (tail := tail) (bs := b.payload ++ tail)).mpr ⟨ok.2.2.1,rfl⟩
  have bound := ok.2.2.2
  rw [ok.2.2.1] at bound
  simp only [bytes, List.append_assoc, read, readLittle_emit fit, Option.bind_eq_bind,
    Option.bind_some, k, s, ok.1, ok.2.1, bound, and_self, ↓reduceIte, take,
    Option.pure_def, f]

theorem read_iff : read w xs = some (b,tail) ↔ Valid w b ∧ xs = b.bytes ++ tail := by
  constructor
  · intro h
    obtain ⟨⟨x,r⟩, got, endEq⟩ := Option.bind_eq_some_iff.mp h
    obtain ⟨_,rfl⟩ := readLittle_iff.mp got
    dsimp only at endEq
    split at endEq
    next good =>
      obtain ⟨⟨data,t⟩, cutEq, result⟩ := Option.bind_eq_some_iff.mp endEq
      obtain ⟨le,rfl⟩ := cut_iff.mp cutEq
      cases result
      have recover : 8*(x/8) + 2*(x/2%4) + (decide (x%2 = 1)).toNat = x := by
        rcases Nat.mod_two_eq_zero_or_one x with e | e <;> simp [e] <;> omega
      exact ⟨⟨good.1,good.2.1,le, le.symm ▸ good.2.2⟩, by simp [bytes,word,recover]⟩
    next => contradiction
  · rintro ⟨ok,rfl⟩
    exact read_emit ok _

theorem length (b : Block) : b.bytes.length = 3 + b.payload.length := by
  simp [bytes]

end Block

/-- The framed block sequence is nonempty and ends at the first last bit. -/
inductive BlockStream (w : Nat) : List Block → Bytes → Prop where
  | last {b bits} : Block.Shape w b bits → b.last = true → BlockStream w [b] bits
  | more {b bits bs rest} : Block.Shape w b bits → b.last = false → BlockStream w bs rest →
    BlockStream w (b :: bs) (bits ++ rest)

def readBlocks (w : Nat) : Nat → ByteReader (List Block)
  | 0, _ => none
  | fuel+1, xs => do
    let (b, tail) ← Block.read w xs
    if b.last then some ([b],tail)
    else
      let (bs, rest) ← readBlocks w fuel tail
      return (b :: bs, rest)

variable {w fuel : Nat} {xs tail : Bytes} {bs : List Block}

theorem BlockStream.count (spec : BlockStream w bs xs) : 3 * bs.length ≤ xs.length := by
  induction spec with
  | last h _ =>
    obtain ⟨_,rfl⟩ := Block.shape_iff.mp h
    simp [Block.length]
  | more h _ _ ih =>
    obtain ⟨_,rfl⟩ := Block.shape_iff.mp h
    rw [List.length_cons, List.length_append, Block.length]
    omega

theorem BlockStream.positive (spec : BlockStream w bs xs) : 0 < bs.length := by
  cases spec <;> simp

theorem BlockStream.read (spec : BlockStream w bs xs) (enough : bs.length ≤ fuel)
    (tail : Bytes) : readBlocks w fuel (xs ++ tail) = some (bs,tail) := by
  induction spec generalizing fuel with
  | last h flag =>
    obtain ⟨ok,rfl⟩ := Block.shape_iff.mp h
    cases fuel with
    | zero => simp at enough
    | succ _ => simp [readBlocks, Block.read_emit ok, flag]
  | more h flag _ ih =>
    obtain ⟨ok,rfl⟩ := Block.shape_iff.mp h
    cases fuel with
    | zero => simp at enough
    | succ k =>
      simp only [List.append_assoc, readBlocks, Block.read_emit ok, Option.bind_eq_bind,
        Option.bind_some, flag, Bool.false_eq_true, ↓reduceIte,
        ih (Nat.le_of_succ_le_succ enough), Option.pure_def]

theorem readBlocks_sound (got : readBlocks w fuel xs = some (bs,tail)) :
    ∃ front, BlockStream w bs front ∧ xs = front ++ tail := by
  induction fuel generalizing xs bs with
  | zero => contradiction
  | succ fuel ih =>
    rw [readBlocks] at got
    obtain ⟨⟨b,r⟩, read, eq⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨ok,rfl⟩ := Block.read_iff.mp read
    have h := Block.shape_iff.mpr ⟨ok,rfl⟩
    cases e : b.last with
    | true =>
      simp [e] at eq
      obtain ⟨rfl,rfl⟩ := eq
      exact ⟨_, .last h e, rfl⟩
    | false =>
      simp only [e, Bool.false_eq_true, ↓reduceIte] at eq
      obtain ⟨⟨more,t⟩, run, done⟩ := Option.bind_eq_some_iff.mp eq
      cases done
      obtain ⟨front,spec,rfl⟩ := ih run
      exact ⟨_, .more h e spec, (List.append_assoc ..).symm⟩

theorem blocks_iff :
    readBlocks w (xs.length / 3) xs = some (bs,tail) ↔
      ∃ front, BlockStream w bs front ∧ xs = front ++ tail := by
  constructor
  · exact readBlocks_sound
  · rintro ⟨front, spec, rfl⟩
    exact spec.read (by rw [List.length_append]; have := spec.count; omega) _

end RCompress.Zstd
