import RCompress.Algorithms.CompactSearch

namespace RCompress.Deflate.Describe.Number.Cache.Packed

attribute [local irreducible] pick Finite.All.search

variable {b : Dynamic.Books}

def bits (b : Dynamic.Books) :=
  (((pick (batches (Joint.input b))).bind fun x =>
    Finite.describe .complete b x.fields).map Proposal.bits).getD []

theorem same (count : Dynamic.CountsOK b) : bits b = Finite.All.bits b := by
  rw [bits,pick_eq count]
  rfl

def coder : Coder where
  encode := bits
  ok b count legal := by
    rw [same count]
    exact (Finite.All.certified count legal).1

theorem optimal (count : Dynamic.CountsOK b)
    (legal : Dynamic.Legal .complete b.literals b.distances)
    {other : Wire.Bits} (wire : Dynamic.HeaderSpec .complete b other) :
    (bits b).length ≤ other.length := by
  rw [same count]
  exact (Finite.All.certified count legal).2.2 other wire

theorem raw_eq (ts : List LZ.Token) : raw coder ts = raw Finite.All.coder ts := by
  simp only [raw,emitTo,fields,coder,Finite.All.coder,same (Training.counts ts)]

end RCompress.Deflate.Describe.Number.Cache.Packed
