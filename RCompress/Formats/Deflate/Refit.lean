import RCompress.Algorithms.HeaderDescent

namespace RCompress.Deflate.Describe.Refit
open RCompress.Deflate.Dynamic Wire

def starts (b : Books) := menu.filterMap (prepare .complete b)

def seed (b : Books) := (starts b).minOn? Proposal.length

def search (all : Bool) (n : Nat) (b : Books) :=
  if all then ((starts b).map (fun z => iterate b z n)).minOn? Proposal.length
  else (seed b).map (fun z => iterate b z n)

variable {b : Books} {x y : Proposal} {n : Nat}

theorem start_valid (mem : x ∈ starts b) : Valid b x := by
  obtain ⟨fields,_,hit⟩ := List.mem_filterMap.mp mem
  exact ⟨fields,hit⟩

theorem initial (count : CountsOK b) (legal : Legal .complete b.literals b.distances) :
    ∃ z ∈ starts b, seed b = some z ∧ z.length = (standard.encode b).length := by
  obtain ⟨z,hit,_,_⟩ := exists_best count legal
  have same := chosen hit
  exact ⟨z,List.minOn?_mem hit,hit,by simp [standard,send,hit,same.2.1]⟩

theorem multi (count : CountsOK b) (legal : Legal .complete b.literals b.distances)
    (here : x ∈ starts b) (n : Nat) :
    ∃ y, search true n b = some y ∧ Valid b y ∧ y.length ≤ (iterate b x n).length := by
  let choices := (starts b).map fun z => iterate b z n
  have mem : iterate b x n ∈ choices := List.mem_map.mpr ⟨x,here,rfl⟩
  have selected := List.minOn?_eq_some_minOn (f := Proposal.length) (List.ne_nil_of_mem mem)
  refine ⟨_,selected,?_,List.apply_minOn_le_of_mem mem⟩
  obtain ⟨v,origin,eq⟩ := List.mem_map.mp (List.minOn?_mem selected)
  rw [← eq]
  exact (improves count legal (start_valid origin) n).1

theorem feasible (count : CountsOK b) (legal : Legal .complete b.literals b.distances)
    (all : Bool) (n : Nat) :
    ∃ y, search all n b = some y ∧ Valid b y ∧ y.length ≤ (standard.encode b).length := by
  obtain ⟨z,mem,hit,len⟩ := initial count legal
  obtain ⟨ok,le,_⟩ := improves count legal (start_valid mem) n
  rw [← len]
  cases all with
  | false => exact ⟨_,by simp [search,hit],ok,le⟩
  | true =>
    obtain ⟨y,got,valid,cheap⟩ := multi count legal mem n
    exact ⟨y,got,valid,Nat.le_trans cheap le⟩

def header (all : Bool) (n : Nat) (b : Books) :=
  ((search all n b).map Proposal.bits).getD []

theorem correct (count : CountsOK b) (legal : Legal .complete b.literals b.distances)
    (all : Bool) (n : Nat) :
    HeaderSpec .complete b (header all n b) ∧
    (header all n b).length ≤ (standard.encode b).length := by
  obtain ⟨y,hit,⟨_,valid⟩,le⟩ := feasible count legal all n
  obtain ⟨spec,len,_⟩ := prepared valid
  rw [header,hit,Option.map_some,Option.getD_some]
  exact ⟨spec,len ▸ le⟩

theorem multi_wins (count : CountsOK b) (legal : Legal .complete b.literals b.distances)
    (n : Nat) : (header true n b).length ≤ (header false n b).length := by
  obtain ⟨z,mem,hit,_⟩ := initial count legal
  obtain ⟨y,got,⟨_,valid⟩,le⟩ := multi count legal mem n
  obtain ⟨_,final⟩ := (improves count legal (start_valid mem) n).1
  rw [header,header,got,Option.map_some,Option.getD_some,(prepared valid).2.1]
  simp [search,hit,(prepared final).2.1,le]

def coder (all : Bool) (n : Nat) : Coder where
  encode := header all n
  ok _ count legal := (correct count legal _ _).1

theorem bracket (all : Bool) (n : Nat) (count : CountsOK b)
    (legal : Legal .complete b.literals b.distances) :
    (Joint.coder.encode b).length ≤ ((coder all n).encode b).length ∧
    ((coder all n).encode b).length ≤ (standard.encode b).length :=
  ⟨Joint.no_larger _ count legal,(correct count legal all n).2⟩

end RCompress.Deflate.Describe.Refit
