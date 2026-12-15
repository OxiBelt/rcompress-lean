import RCompress.Algorithms.EndpointSearch

namespace RCompress.Deflate.Describe.Number.Cache
open RCompress.Deflate.Dynamic (Books CountsOK)

attribute [local irreducible] pick Finite.All.search

def emit (b : Books) : Option Proposal := do
  let best ← pick (batches (Joint.input b))
  Finite.describe .complete b best.fields

def bits (b : Books) := ((emit b).map Proposal.bits).getD []

theorem identity (b : Books) : bits b = Finite.All.bits b := by
  rw [bits,emit,pick_eq]
  rfl

theorem optimal {b : Books} (count : CountsOK b)
    (legal : Dynamic.Legal .complete b.literals b.distances) :
    Dynamic.HeaderSpec .complete b (bits b) ∧
      ∀ other, Dynamic.HeaderSpec .complete b other → (bits b).length ≤ other.length := by
  rw [identity]
  exact ⟨(Finite.All.certified count legal).1,(Finite.All.certified count legal).2.2⟩

def coder : Coder := ⟨bits,fun _ count legal => (optimal count legal).1⟩

theorem raw_eq (ts : List LZ.Token) : raw coder ts = raw Finite.All.coder ts := by
  have enc : coder.encode = Finite.All.coder.encode := funext identity
  unfold raw emitTo fields
  rw [enc]

end RCompress.Deflate.Describe.Number.Cache
