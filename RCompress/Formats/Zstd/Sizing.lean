import RCompress.Algorithms.ZstdQuotient
import RCompress.Formats.Zstd.GroupStream

/-! Count a complete predefined sequence section without carrying
    the full entropy states or building lists of bits. -/
namespace RCompress.Zstd.Quotient
open RCompress.Zstd.Seq Wire

structure Summary where
  state : Class
  bits : Nat
  count : Nat
  deriving Repr, DecidableEq, BEq

def blank : Summary := ⟨project zero,0,0⟩

def extra (q : Sequence) :=
  q.offset.log2 + (Band.selected matchBands q.length).width +
    (Band.selected litBands q.literals).width

def prepend (q : Sequence) (tail : Summary) : Summary :=
  let (x,moves) := applySymbols (codes q) tail.state
  let fee := if tail.count = 0 then 0 else moves
  ⟨x,extra q + fee + tail.bits,tail.count+1⟩

def tally (qs : List Sequence) := qs.foldr prepend blank

theorem extra_eq (q : Sequence) : extra q = (extras q).length := by
  simp [extra,extras,Band.tailBits,high_length,Nat.add_assoc]

theorem count_eq (qs : List Sequence) : (tally qs).count = qs.length := by
  induction qs with
  | nil => rfl
  | cons q qs ih =>
    change (tally qs).count+1 = qs.length+1
    rw [ih]

variable {qs : List Sequence} {x : States} {bs : Bits}

theorem tally_eq (hit : encodeChain defaults qs = some (x,bs)) :
    tally qs = ⟨project x,bs.length,qs.length⟩ := by
  induction qs generalizing x bs with
  | nil => contradiction
  | cons q qs ih =>
    rw [encodeChain] at hit
    split at hit
    next good =>
      split at hit
      next last =>
        subst qs
        obtain ⟨⟨_,_⟩,edge,done⟩ := Option.bind_eq_some_iff.mp hit
        cases done
        change prepend q blank = _
        simp [prepend,blank,previous_cost edge,extra_eq]
      next earlier =>
        obtain ⟨⟨y,tail⟩,next,step⟩ := Option.bind_eq_some_iff.mp hit
        obtain ⟨⟨_,_⟩,edge,done⟩ := Option.bind_eq_some_iff.mp step
        cases done
        change prepend q (tally qs) = _
        simp [ih next,prepend,previous_cost edge,extra_eq,earlier,Nat.add_assoc]
    next => contradiction

def amount (n : Nat) := if n < 128 then 1 else if n < 32512 then 2 else 3

def sectionSize (s : Summary) :=
  if s.count = 0 then 1 else amount s.count + 1 + ((17+s.bits)/8+1)

theorem amount_eq (n : Nat) : (writeAmount n).length = amount n := by
  unfold writeAmount amount
  split
  · simp
  · split <;> simp

theorem size_eq (ok : qs ≠ [] → standard qs = some (Group.pack qs)) :
    sectionSize (tally qs) = (Group.pack qs).length := by
  by_cases empty : qs = []
  · subst qs;simp [sectionSize,count_eq,Group.pack,writeAmount]
  have success := ok empty
  rw [standard] at success
  split at success
  next positive =>
    obtain ⟨payload,enc,eq⟩ := Option.bind_eq_some_iff.mp success
    obtain ⟨⟨x,bs⟩,hit,done⟩ := Option.bind_eq_some_iff.mp enc
    cases done
    change some _ = some _ at eq
    have head : (initBits defaults x).length = 17 := by
      simp only [initBits,List.length_append,high_length];rfl
    rw [← Option.some.inj eq,tally_eq hit,List.length_append,List.length_append,amount_eq,
      Reverse.finish_size,List.length_append,head]
    simp [sectionSize,empty]
  next => contradiction

def literalHeader (n : Nat) := if n < 32 then 1 else if n < 4096 then 2 else 3

def literalSize (xs : Bytes) :=
  let n := xs.length
  let rle := 1 < n ∧ xs.all (· == xs.headD 0)
  literalHeader n + if rle then 1 else n

theorem raw_eq (n k : Nat) :
    (Literals.rawHeader k n).length = literalHeader n := by
  unfold Literals.rawHeader literalHeader
  split
  · simp [pack_length]
  · split <;> simp [pack_length]

theorem literal_eq (xs : Bytes) : literalSize xs = (Literals.store xs).length := by
  have eq : xs.all (· == xs.headD 0) = true ↔ xs = List.replicate xs.length (xs.headD 0) := by
    simp [List.all_eq_true,List.eq_replicate_iff]
  simp only [literalSize,Literals.store,eq]
  split <;> simp [raw_eq]

end RCompress.Zstd.Quotient
