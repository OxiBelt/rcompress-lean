import RCompress.Algorithms.HeaderProbe

namespace RCompress.Deflate.Describe.Refit
open RCompress.Deflate.Dynamic Wire

def explore (n : Nat) (b : Books) :=
  ((enlarged b).map (fun z => iterate b z n)).minOn? Proposal.length

variable {b : Books}

theorem explores (count : CountsOK b) (legal : Legal .complete b.literals b.distances)
    (n : Nat) :
    ∃ x, explore n b = some x ∧ HeaderSpec .complete b x.bits ∧
      x.bits.length = x.length ∧ x.length ≤ (header true n b).length := by
  obtain ⟨z,hit,⟨_,done⟩,_⟩ := feasible count legal true n
  have was : z ∈ (starts b).map (fun u => iterate b u n) := List.minOn?_mem hit
  have present : z ∈ (enlarged b).map (fun u => iterate b u n) := by
    rw [enlarged,List.map_append]
    exact List.mem_append.mpr (.inl was)
  have got := List.minOn?_eq_some_minOn (f := Proposal.length) (List.ne_nil_of_mem present)
  have member := List.minOn?_mem got
  obtain ⟨x,hx,eq⟩ := List.mem_map.mp member
  have ok := (improves count legal (enlarged_valid hx) n).1
  rw [eq] at ok
  obtain ⟨ds,candidate⟩ := ok
  obtain ⟨spec,size,_⟩ := prepared candidate
  refine ⟨_,got,spec,size,?_⟩
  rw [header,hit,Option.map_some,Option.getD_some,(prepared done).2.1]
  exact List.apply_minOn_le_of_mem present

def advanced (n : Nat) (b : Books) := ((explore n b).map Proposal.bits).getD []

def enhanced (n : Nat) : Coder where
  encode := advanced n
  ok b count legal := by
    obtain ⟨x,hit,spec,_⟩ := explores count legal n
    rwa [advanced,hit,Option.map_some,Option.getD_some]

theorem chain (count : CountsOK b) (legal : Legal .complete b.literals b.distances) (n : Nat) :
    (Joint.coder.encode b).length ≤ (advanced n b).length ∧
    (advanced n b).length ≤ (header true n b).length ∧
    (header true n b).length ≤ (header false n b).length ∧
    (header false n b).length ≤ (standard.encode b).length := by
  refine ⟨Joint.no_larger (enhanced n) count legal,?_,multi_wins count legal n,
    (correct count legal false n).2⟩
  obtain ⟨z,hit,_,length,le⟩ := explores count legal n
  rwa [advanced,hit,Option.map_some,Option.getD_some,length]

theorem trials (b : Books) : (enlarged b).length ≤ 9 := by
  rw [enlarged,List.length_append,starts]
  exact Nat.add_le_add (List.length_filterMap_le ..) (List.length_filterMap_le ..)

end RCompress.Deflate.Describe.Refit
