import RCompress.Algorithms.RecentFold
import RCompress.Cost.RunPay

namespace RCompress.Brotli.Encode.Optimal
open Wire

def Fixed (ts : Trees) (p : Rates) := Run.Known ts.commands p.commands ∧ Run.Known ts.distances p.distances

def Supported (ts : Trees) (qs : List Packet) :=
  (∀ i ∈ cmdEvents qs, ts.commands.Active i) ∧ (∀ i ∈ distEvents qs, ts.distances.Active i)

def words (c : Code) (xs : List Nat) := (xs.map (fun i => (c.word i).length)).sum

def amount (mode : Config) (ts : Trees) (qs : List Packet) :=
  words ts.commands (cmdEvents qs) + words ts.distances (distEvents qs) + suffix mode.params qs

def measured (mode : Config) (ts : Trees) (q : Packet) :=
  (ts.commands.word q.tag).length + ((q.distance.map (fun i =>
    (ts.distances.word i.code).length)).getD 0) + extras mode.params q

variable {p : Rates} {ts : Trees} {mode : Config} {qs : List Packet}
  {q : Packet} {price : Nat}

theorem packet (ok : Fixed ts p) :
    fare mode p q = some price ↔
    ts.commands.Active q.tag ∧ (∀ i, q.distance = some i → ts.distances.Active i.code) ∧
    price = measured mode ts q := by
  obtain ⟨cmd,dist⟩ := ok
  unfold Run.Known at cmd dist
  rw [fare]
  simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,cmd,Rates.ref,Option.pure_def,Option.some.injEq,measured]
  cases q.distance with
  | none => simp;grind
  | some i => simp [dist,and_assoc];grind

theorem lowered (mode : Config) (ts : Trees) (q : Packet) (qs : List Packet) :
    amount mode ts (q::qs) = measured mode ts q + amount mode ts qs := by
  unfold amount measured
  simp only [cmdEvents,distEvents,List.filterMap_cons,suffix,List.map_cons,List.sum_cons]
  cases q.distance <;> simp [words] <;> omega

theorem present : Supported ts (q::qs) ↔
    ts.commands.Active q.tag ∧ (∀ i, q.distance = some i → ts.distances.Active i.code) ∧
      Supported ts qs := by
  unfold Supported
  simp only [cmdEvents,distEvents,List.filterMap_cons,List.map_cons,List.forall_mem_cons]
  cases q.distance <;> simp <;> grind

theorem valued (ok : Fixed ts p) :
    Costed mode p qs price ↔ Supported ts qs ∧ price = amount mode ts qs := by
  induction qs generalizing price with
  | nil =>
    constructor
    · intro h;cases h;exact ⟨by simp [Supported,cmdEvents,distEvents],rfl⟩
    · rintro ⟨_,rfl⟩;exact .nil
  | cons q qs ih =>
    rw [present,lowered]
    constructor
    · intro cost
      cases cost with
      | cons first tail =>
        obtain ⟨a,b,rfl⟩ := (packet ok).mp first
        obtain ⟨c,rfl⟩ := ih.mp tail
        exact ⟨⟨a,b,c⟩,rfl⟩
    · rintro ⟨⟨a,b,c⟩,rfl⟩
      exact .cons ((packet ok).mpr ⟨a,b,rfl⟩) (ih.mpr ⟨c,rfl⟩)

end RCompress.Brotli.Encode.Optimal
