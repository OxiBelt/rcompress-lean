import RCompress.Algorithms.OptimalArithmetic
import RCompress.Formats.Deflate.ZeroHeader

namespace RCompress.Deflate.Describe.Finite.All
open RCompress.Deflate.Dynamic Wire

def design (b : Books) := search (batches (Joint.input b))

def emit (b : Books) : Option Proposal := do
  let x ← design b
  describe .complete b x.fields

def bits (b : Books) := ((emit b).map Proposal.bits).getD []

attribute [local irreducible] search Joint.search

theorem same (b : Books) :
    (emit b).map Proposal.length = (Joint.emit b).map Proposal.length := by
  rw [emit,Joint.emit,design,search_eq,Joint.design]
  cases Joint.search (batches (Joint.input b)) with
  | none => rfl
  | some x =>
    simp only [Option.bind_eq_bind,Option.bind_some,eval,unchanged]

variable {b : Books}

theorem witness (count : CountsOK b) (legal : Legal .complete b.literals b.distances) :
    ∃ z, emit b = some z ∧ HeaderSpec .complete b z.bits ∧
      z.bits.length = (Joint.bitsOf b).length := by
  obtain ⟨_,_,base⟩ := write_exists count legal
  obtain ⟨old,eq,_,_⟩ := Joint.against count legal base
  have h := same b
  rw [eq,Option.map_some] at h
  obtain ⟨z,done,len⟩ := Option.map_eq_some_iff.mp h
  have oldResult := eq
  rw [Joint.emit] at oldResult
  obtain ⟨_,_,prior⟩ := Option.bind_eq_some_iff.mp oldResult
  have got := done
  rw [emit] at got
  obtain ⟨_,_,valid⟩ := Option.bind_eq_some_iff.mp got
  have correct := sound valid
  refine ⟨_,done,correct.1,?_⟩
  rw [correct.2.1,len,Joint.bitsOf,eq,Option.map_some,Option.getD_some,(prepared prior).2.1]

theorem certified (count : CountsOK b) (legal : Legal .complete b.literals b.distances) :
    HeaderSpec .complete b (bits b) ∧ (bits b).length = (Joint.bitsOf b).length ∧
      ∀ other, HeaderSpec .complete b other → (bits b).length ≤ other.length := by
  obtain ⟨z,got,valid,size⟩ := witness count legal
  rw [bits,got,Option.map_some,Option.getD_some]
  exact ⟨valid,size,fun other yes => Nat.le_trans (Nat.le_of_eq size)
    ((Joint.certified count legal).2 other yes)⟩

def coder : Coder := ⟨bits,fun _ count legal => (certified count legal).1⟩

theorem raw_size {h xs : Bytes} {ts : List LZ.Token} (valid : LZ.Expands limits h ts xs) :
    (raw coder ts).length = (raw Joint.coder ts).length := by
  rw [Describe.size coder valid,Describe.size Joint.coder valid]
  have equal : (coder.encode (Training.train ts)).length =
      (Joint.coder.encode (Training.train ts)).length :=
    (certified (Training.counts ts) (Training.legal ts)).2.1
  rw [equal]

end RCompress.Deflate.Describe.Finite.All
