import RCompress.Formats.Zstd.Report.ZstdFault
import RCompress.Cost.LaneCost

namespace RCompress.Zstd.Report
open Wire Incremental Huffman

def exceeded (budget maximum needed : Nat) :=
  if maximum < needed then Fault.blockLimit needed maximum else Fault.output needed budget

def literalBody (prior : Option Book) (h : Literals.Header) (xs : Bytes) :
    Result (Bytes × Option Book × Bytes) := do
  let minSize := Literals.Lane.minimum h
  if h.packed < minSize then .error (.literalSize h.packed minSize) else
    let (payload,tail) ← require .literalData (cut h.packed xs)
    let (out,next) ← require .literalData (Literals.decode prior h payload)
    return (out,next,tail)

def literals (prior : Option Book) (budget maximum : Nat) (input : Bytes) :
    Result (Bytes × Option Book × Bytes) := do
  let (h,content) ← require .literalHeader (Literals.readHeader input)
  if h.size ≤ min budget maximum then literalBody prior h content
  else .error (exceeded budget maximum h.size)

theorem tooShort {prior : Option Book} {h : Literals.Header} {xs payload tail : Bytes}
    (short : h.packed < Literals.Lane.minimum h) (found : cut h.packed xs = some (payload,tail)) :
    Literals.decode prior h payload = none := by
  cases hit : Literals.decode prior h payload with
  | none => rfl
  | some pair =>
    obtain ⟨_,_⟩ := pair
    have need := Literals.Lane.dataCost (Literals.data_exact.mp hit)
    rw [(cut_iff.mp found).1] at need;omega

theorem body_eq (prior : Option Book) (h : Literals.Header) (xs : Bytes) :
    (literalBody prior h xs).toOption =
      (do let (payload,tail) ← cut h.packed xs
          let (out,next) ← Literals.decode prior h payload
          return (out,next,tail)) := by
  dsimp only [literalBody];split
  next short =>
    cases hit : cut h.packed xs with
    | none => rfl
    | some pair =>
      obtain ⟨payload,r⟩ := pair
      simp only [Option.bind_eq_bind,Option.bind_some,tooShort (prior := prior) short hit,
        Option.bind_none];rfl
  next =>
    rw [bind,erased]
    cases cut h.packed xs with
    | none => rfl
    | some pair =>
      cases pair
      dsimp only [Option.bind_eq_bind,Option.bind_some]
      rw [bind,erased]
      rfl

theorem literals_eq (prior : Option Book) (k cap : Nat) (bs : Bytes) :
    (literals prior k cap bs).toOption = Literals.read prior (min k cap) bs := by
  rw [literals,bind,erased,Literals.read]
  cases Literals.readHeader bs with
  | none => rfl
  | some pair =>
    cases pair
    dsimp only [Option.bind_eq_bind,Option.bind_some]
    split
    · exact body_eq ..
    · rfl

theorem need {k cap n : Nat} (fail : ¬n ≤ min k cap) :
    (cap < n ∧ exceeded k cap n = .blockLimit n cap) ∨
    (n ≤ cap ∧ k < n ∧ exceeded k cap n = .output n k) := by
  unfold exceeded;split
  · exact .inl ⟨by omega,rfl⟩
  · exact .inr ⟨by omega,by omega,rfl⟩

end RCompress.Zstd.Report
