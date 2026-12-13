import RCompress.Pipeline.ByteLanes
import RCompress.Algorithms.ExchangeGate

namespace RCompress.Zstd.Huffman.Forward
open Literals

def packet (p : Proposal) (xs : Bytes) (q : Ticket) :=
  let payload := p.description.getD [] ++ encode p.book xs q
  header p.name xs.length payload.length q.multi ++ payload

theorem packet_eq (p : Proposal) (xs : Bytes) (four : Bool) :
    packet p xs (exactTicket p.book xs four) = p.data xs four := by
  rw [packet,encode_eq,written]
  cases four <;> rfl

/-- Price first. Only force the description and compile the numeral
    table if this offer reaches the final writer. -/
def install (b : Book) (xs : Bytes) (bytes : Nat) (desc : Unit → Option Bytes) (base : Offer) :
    Offer :=
  match price b xs (layout xs.length) with
  | none => base
  | some q =>
    let n := fee xs.length + (bytes + q.bytes)
    if n < base.size then ⟨n,some b,fun _ => packet ⟨b,desc ()⟩ xs q⟩
    else base

theorem install_eq (b : Book) (xs : Bytes) (bytes : Nat) (desc : Unit → Option Bytes)
    (base : Offer) (count : bytes = ((desc ()).getD []).length) :
    install b xs bytes desc base = (Proposal.mk b (desc ())).improve xs base := by
  cases h : price b xs (layout xs.length) with
  | none =>
    have no := predicts b xs
    rw [h,Option.map_none] at no
    simp [install,h,Proposal.improve,Proposal.score,← no]
  | some q =>
    obtain ⟨ok,rfl⟩ := price_exact.mp h
    let p : Proposal := ⟨b,desc ()⟩
    have score : p.score xs = some (fee xs.length + (bytes +
        (exactTicket b xs (layout xs.length)).bytes)) :=
      Proposal.scored.mpr ⟨ok,by rw [predicted,count];rfl⟩
    have ready : packet p xs (exactTicket b xs (layout xs.length)) =
        p.data xs (layout xs.length) := packet_eq p _ _
    change _ = p.improve xs base
    rw [install,h,Proposal.improve,score]
    simp only [p] at ready ⊢
    rw [ready]

def carry (old : Option Book) (xs : Bytes) :=
  let base := storage old xs
  match old with
  | none => base
  | some b => if b.depth ≤ 11 then install b xs 0 (fun _ => none) base else base

theorem carry_eq (old : Option Book) (xs : Bytes) : carry old xs = Literals.carry old xs := by
  cases old with
  | none => rfl
  | some b =>
    simp only [carry,Literals.carry]
    split
    · exact install_eq _ _ _ _ _ rfl
    · rfl

def select (old : Option Book) (xs : Bytes) :=
  let base := carry old xs
  if Training.varied xs then
    let b := Training.book xs
    install b xs (Exchange.headerSize b) (fun _ => some (Training.emit b)) base
  else base

theorem select_eq (old : Option Book) (xs : Bytes) : select old xs = adaptive old xs := by
  rw [select,adaptive,carry_eq]
  split
  next many => exact install_eq _ _ _ _ _ (Exchange.previewTree (Training.complete many)).symm
  next => rfl

def scheme : Scheme where
  select := select
  valid old xs cap := by rw [select_eq];exact adaptive_ok cap old

theorem scheme_eq : scheme = Literals.trained := by
  unfold scheme Literals.trained
  congr 1
  exact funext fun old => funext (select_eq old)

theorem frame_eq (src : Group.Source) (n : Nat) (xs : Bytes) :
    Group.frame (Group.withTrees scheme src) n xs =
      Group.frame (Group.withTrees Literals.trained src) n xs := by
  rw [scheme_eq]

end RCompress.Zstd.Huffman.Forward
