import RCompress.Algorithms.Demand.LiveSplit
import RCompress.Checksum.EndpointRead

namespace RCompress.LZ.Demand
open Std

structure Script where
  need : Set
  plan : List Query

def atPos (b : Nat) (t : Token) (i : Nat) : Query := ⟨b,t,i-b⟩
def finish (q : Query) := q.base+q.count

def advance (cap b : Nat) (t : Token) (q : Script) : Script :=
  let (left,right) := carve b q.need
  let front := right.map (atPos b t)
  ⟨left.insertMany (front.flatMap (Query.needs · cap)),front++q.plan⟩

theorem grows {i : Nat} {s : Script} {cap b : Nat} {t : Token} :
    i ∈ (advance cap b t s).need ↔
      i ∈ s.need ∧ i ≤ b ∨
        ∃ j ∈ s.need, b < j ∧ i ∈ (atPos b t j).needs cap := by
  simp only [advance,TreeSet.mem_insertMany_list,List.contains_iff_mem,
    List.mem_flatMap,List.mem_map,(partition b s.need i).1]
  simp only [(fun k => (partition b s.need k).2)]
  grind

end RCompress.LZ.Demand
