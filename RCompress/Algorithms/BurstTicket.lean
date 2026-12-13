import RCompress.Spec.BurstToll

namespace RCompress.Brotli.Encode.Optimal.Burst
open Cache

structure Ticket where
  index : Index
  cost : Nat
  deriving BEq, Repr, Inhabited

def toll (m : Config) (p : Rates) (i : Index) : Option Nat := do
  return (← p.distances i.code) + m.params.bits i.code

def sell (m : Config) (p : Rates) (i : Index) : Option Ticket :=
  if i.code = 0 then none else do return ⟨i,← toll m p i⟩

def buy (m : Config) (p : Rates) (r : Recent) (d : Nat) : Option Ticket :=
  ((aliases m r d).filterMap (sell m p)).minOn? Ticket.cost

abbrev Pass := Slot → Option Ticket

def bill (f : Pass) : Toll := fun i => (f i).map Ticket.cost

def chosen (f : Pass) (i : Slot) := ((f i).getD default).index

def memo (m : Config) (p : Rates) (r : Recent) : Pass :=
  let table := Array.ofFn fun i => buy m p (view r i) r.last
  fun i => table[i.val]'(by rw [Array.size_ofFn];exact i.isLt)

variable {m : Config} {p : Rates} {r : Recent} {i : Slot} {k w : Nat}
  {j : Index} {t : Ticket} {d : Nat}

theorem hit : memo m p r i = buy m p (view r i) r.last := by simp [memo]

theorem available : sell m p j = some t ↔
    j.code ≠ 0 ∧ t.index = j ∧ toll m p j = some t.cost := by
  cases t
  by_cases eq : j.code = 0 <;> simp [sell,eq]
  cases toll m p j <;> simp [eq_comm]

theorem fromBill (price : bill (memo m p r) i = some k) :
    let j := chosen (memo m p r) i
    j ∈ aliases m (view r i) r.last ∧ j.code ≠ 0 ∧ toll m p j = some k := by
  obtain ⟨t,got,rfl⟩ := Option.map_eq_some_iff.mp price
  simp only [chosen,got,Option.getD_some]
  rw [hit] at got
  obtain ⟨j,found,use⟩ := List.mem_filterMap.mp (List.minOn?_mem got)
  obtain ⟨pos,rfl,h⟩ := available.mp use
  exact ⟨found,pos,h⟩

theorem optimalBill (nonzero : j.code ≠ 0) (ok : j ∈ aliases m (view r i) r.last)
    (given : toll m p j = some k) : ∃ n ≤ k, bill (memo m p r) i = some n := by
  have mem : Ticket.mk j k ∈ (aliases m (view r i) r.last).filterMap (sell m p) :=
    List.mem_filterMap.mpr ⟨_,ok,available.mpr ⟨nonzero,rfl,given⟩⟩
  have win := List.minOn?_eq_some_minOn (f := Ticket.cost) (List.ne_nil_of_mem mem)
  rw [bill,hit,buy,win]
  exact ⟨_,List.apply_minOn_le_of_mem mem,rfl⟩

end RCompress.Brotli.Encode.Optimal.Burst
