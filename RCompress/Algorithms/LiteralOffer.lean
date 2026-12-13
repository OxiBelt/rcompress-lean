import RCompress.Algorithms.LiteralPreview

namespace RCompress.Zstd.Literals
open Huffman

/-- The full literal data are written only for a chosen proposal. -/
structure Offer where
  size : Nat
  next : Option Book
  write : Unit → Bytes

def Offer.data (o : Offer) := o.write ()

def Offer.Valid (o : Offer) (old : Option Book) (xs : Bytes) :=
  Section old xs o.next o.data ∧ o.data.length = o.size ∧ o.size ≤ (store xs).length

def storage (old : Option Book) (xs : Bytes) : Offer :=
  let bytes := store xs
  ⟨bytes.length,old,fun _ => bytes⟩

/-- Missing description means reuse. An explicit description transmits
    a fresh book and may replace the previous book in later blocks. -/
structure Proposal where
  book : Book
  description : Option Bytes

namespace Proposal

def tree (p : Proposal) := (p.description.getD []).length
def name (p : Proposal) := if p.description.isSome then 2 else 3

def legal (p : Proposal) (old : Option Book) :=
  match p.description with
  | none => old = some p.book ∧ p.book.depth ≤ 11
  | some desc => BookSpec p.book desc

def data (p : Proposal) (xs : Bytes) (four : Bool) :=
  let raw := p.description.getD [] ++ packStreams p.book four xs
  header p.name xs.length raw.length four ++ raw

def score (p : Proposal) (xs : Bytes) : Option Nat := do
  let bytes ← preview p.book xs
  some (fee xs.length + (p.tree + bytes))

def improve (p : Proposal) (xs : Bytes) (base : Offer) : Offer :=
  match p.score xs with
  | some charge =>
    if charge < base.size then
      ⟨charge,some p.book,fun _ => p.data xs (layout xs.length)⟩
    else base
  | none => base

variable {p : Proposal} {xs : Bytes} {old : Option Book} {base : Offer} {n : Nat}

theorem scored : p.score xs = some n ↔
    Supported p.book.alphabet xs ∧ n = quote p.book p.tree xs := by
  rw [score,Option.bind_eq_bind,Option.bind_eq_some_iff]
  constructor
  · rintro ⟨_,hit,eq⟩
    obtain ⟨ok,rfl⟩ := preview_exact.mp hit
    exact ⟨ok,(Option.some.inj eq).symm⟩
  · rintro ⟨ok,rfl⟩
    exact ⟨_,preview_exact.mpr ⟨ok,rfl⟩,rfl⟩

theorem sizeData (p : Proposal) (xs : Bytes) (four : Bool) :
    (p.data xs four).length =
      (header p.name xs.length (p.tree + (packStreams p.book four xs).length) four).length +
        (p.tree + (packStreams p.book four xs).length) := by
  simp only [data,List.length_append,tree]

theorem exact (p : Proposal) (xs : Bytes) (base : Offer)
    (ok : Supported p.book.alphabet xs) :
    (p.improve xs base).size = min base.size (quote p.book p.tree xs) := by
  rw [improve,scored.mpr ⟨ok,rfl⟩]
  dsimp only
  split
  · dsimp only;omega
  · omega

theorem monotone (p : Proposal) (xs : Bytes) (base : Offer) :
    (p.improve xs base).size ≤ base.size := by
  rw [improve];split
  · split <;> simp_all only [Nat.le_refl] <;> omega
  · exact Nat.le_refl _

theorem wins (ok : Supported p.book.alphabet xs) {four : Bool}
    (legal : Encodable xs.length (p.tree + (packStreams p.book four xs).length) four) :
    (p.improve xs base).size ≤ (p.data xs four).length := by
  rw [exact p xs base ok,sizeData]
  exact Nat.le_trans (Nat.min_le_right ..) (optimistic _ legal)

theorem sound (allowed : p.legal old) (live : Supported p.book.alphabet xs)
    (cap : xs.length ≤ 131072) (small : quote p.book p.tree xs < (store xs).length) :
    Section old xs (some p.book) (p.data xs (layout xs.length)) ∧
    (p.data xs (layout xs.length)).length = quote p.book p.tree xs := by
  obtain ⟨ok,sz⟩ := usable p.name cap small
  refine ⟨?_,by rw [sizeData,sz];rfl⟩
  obtain ⟨book,desc⟩ := p
  cases desc with
  | none =>
    obtain ⟨rfl,d⟩ := allowed
    rw [show (Proposal.mk book none).tree = 0 from rfl,Nat.zero_add] at ok
    exact reuse_spec d live cap ok
  | some desc =>
    have fit : Encodable xs.length (desc ++ packStreams book (layout xs.length) xs).length
        (layout xs.length) := by rw [List.length_append];exact ok
    exact fresh_spec old allowed live cap fit

theorem improve_ok (allowed : p.legal old) (valid : base.Valid old xs)
    (cap : xs.length ≤ 131072) : (p.improve xs base).Valid old xs := by
  rw [improve]
  split
  next charge got =>
    obtain ⟨live,rfl⟩ := scored.mp got
    split
    next win =>
      have smaller := Nat.lt_of_lt_of_le win valid.2.2
      have result := sound allowed live cap smaller
      exact ⟨result.1,result.2,Nat.le_of_lt smaller⟩
    next => exact valid
  next => exact valid

end Proposal
end RCompress.Zstd.Literals
