import RCompress.Formats.Zstd.Dict.DictFormat
import RCompress.Formats.Zstd.Huffman.BankWire

namespace RCompress.Zstd.Dict
open FSE

def checked : Nat → Distribution → Bool
  | mass, [] => mass == 0
  | mass, x::xs =>
    0 < mass && -1 ≤ x && x.natAbs ≤ mass && checked (mass-x.natAbs) xs

theorem fits_eq (n : Nat) (ps : Distribution) : checked n ps = true ↔ Fits n ps := by
  induction ps generalizing n with
  | nil => simp [checked,Fits]
  | cons _ _ ih => simp only [checked,Bool.and_eq_true,decide_eq_true_eq,ih,Fits,and_assoc]

def eligible (d : Description) (l k : Nat) :=
  decide (5 ≤ d.log ∧ d.log < 21 ∧ d.log ≤ l ∧ d.weights.length ≤ k ∧ multiple d.weights) &&
    checked (2^d.log) d.weights

theorem eligible_iff (d : Description) (l k : Nat) :
    eligible d l k = true ↔ d.Valid l k := by
  simp only [eligible,Bool.and_eq_true,decide_eq_true_eq,fits_eq,Description.Valid,and_assoc]

structure Parameters where
  book : Huffman.Book
  weights : List Nat
  ll : Description
  off : Description
  ml : Description

structure Parameters.Valid (p : Parameters) : Prop where
  complete : Huffman.Complete p.weights p.book.widths p.book.depth
  literals : p.ll.Valid 9 36
  offsets : p.off.Valid 8 p.off.weights.length
  matchesTable : p.ml.Valid 9 53

def Parameters.tables (p : Parameters) : Tables :=
  ⟨p.book,⟨build p.ll.log p.ll.weights,build p.off.log p.off.weights,build p.ml.log p.ml.weights⟩⟩

def Parameters.spell (p : Parameters) : Spelling :=
  ⟨Huffman.Dyadic.send p.weights,p.off.bytes,p.ml.bytes,p.ll.bytes⟩

def Parameters.accept (p : Parameters) :=
  Huffman.finish p.weights == some (p.book.widths,p.book.depth) &&
    eligible p.ll 9 36 && eligible p.off 8 p.off.weights.length && eligible p.ml 9 53

theorem Parameters.accept_iff (p : Parameters) : p.accept = true ↔ p.Valid := by
  simp only [Parameters.accept,Bool.and_eq_true,beq_iff_eq,Huffman.finish_iff,eligible_iff,and_assoc]
  exact ⟨fun h => ⟨h.1,h.2.1,h.2.2.1,h.2.2.2⟩,fun h =>
    ⟨h.complete,h.literals,h.offsets,h.matchesTable⟩⟩

theorem Parameters.Valid.sound {p : Parameters} (ok : p.Valid) : Sends p.spell p.tables :=
  ⟨⟨_,(Huffman.Dyadic.send_spec ok.complete).1,ok.complete⟩,
    .normalized (.inl rfl) ok.offsets.emits,
    .normalized (.inr rfl) ok.matchesTable.emits,
    .normalized (.inr rfl) ok.literals.emits⟩

def encode (r : WindowRule) (c : Content) (p : Parameters) :=
  if ok : p.accept = true then
    write r c p.spell p.tables ((p.accept_iff).mp ok).sound
  else none

theorem encode_iff {r : WindowRule} {c : Content} {p : Parameters} {xs : Bytes} :
    encode r c p = some xs ↔ p.Valid ∧ c.admissible r p.spell.size ∧ xs = c.emit p.spell := by
  rw [encode]
  split
  next ok =>
    rw [write]
    have yes := p.accept_iff.mp ok
    split
    next fit => exact ⟨fun e => ⟨yes,fit,(Option.some.inj e).symm⟩,fun a => congrArg some a.2.2.symm⟩
    next bad => exact ⟨fun no => by contradiction,fun h => (bad h.2.1).elim⟩
  next no => simp [mt p.accept_iff.mpr no]

theorem decode {r : WindowRule} {c : Content} {p : Parameters} {xs : Bytes}
    (hit : encode r c p = some xs) : readDictionary r xs = some (c.value p.tables) := by
  obtain ⟨yes,fit,rfl⟩ := encode_iff.mp hit
  exact dictionary_iff.mpr (pack yes.sound fit)

end RCompress.Zstd.Dict
