import RCompress.Algorithms.Waves.DirectObjective
import RCompress.Oracle.Paths

namespace RCompress.LZ.Wave.Joint.Oracle
open Direct

variable {σ τ : Type}

def spellings (g : Tariff σ τ) (ts : List Token) :=
  (g.all ts).filterMap g.close

/-- Full Cartesian product, with multiplicity retained. -/
def raw (g : Tariff σ τ) (paths : List (List Token)) (w cap : Nat) : List Price :=
  paths.flatMap fun ts =>
    let plans := Rebase.routes cap ts [mode w]
    (spellings g ts).flatMap fun bits => plans.map (fun us => (bits,us.length))

def pareto (xs : List Price) :=
  let ys := xs.eraseDups
  ys.filter fun x => ys.all fun y => decide (Under y x → y = x)

def reference (g : Tariff σ τ) (p : Limits) (h v : Bytes) (w cap : Nat) :=
  pareto (raw g (LZ.enumerate p h v) w cap)

variable {paths : List (List Token)} {g : Tariff σ τ} {domain : Domain}
    {w cap : Nat} {x : Price}

theorem full (complete : ∀ ts, ts ∈ paths ↔ domain ts) :
    x ∈ raw g paths w cap ↔ Attained g domain w cap x := by
  rw [raw,List.mem_flatMap]
  constructor
  · rintro ⟨ts,mem,rest⟩
    obtain ⟨bits,code,other⟩ := List.mem_flatMap.mp rest
    obtain ⟨tasks,hit,rfl⟩ := List.mem_map.mp other
    obtain ⟨ops,prog,valid⟩ := Rebase.routes_iff.mp hit
    exact ⟨_,(complete _).mp mem,Tariff.closed.mp code,_,prog,_,valid,rfl⟩
  · rintro ⟨ts,ok,price,ops,prog,tasks,legal,cost⟩
    exact ⟨_,(complete _).mpr ok,List.mem_flatMap.mpr ⟨x.1,Tariff.closed.mpr price,
      List.mem_map.mpr ⟨tasks,Rebase.routes_iff.mpr ⟨_,prog,legal⟩,Prod.ext rfl cost⟩⟩⟩

theorem undominated {xs : List Price} :
    x ∈ pareto xs ↔ x ∈ xs ∧ ∀ y ∈ xs, Under y x → y = x := by
  simp only [pareto,List.mem_filter,List.mem_eraseDups,List.all_eq_true,decide_eq_true_eq]

theorem result (complete : ∀ ts, ts ∈ paths ↔ domain ts) :
    x ∈ pareto (raw g paths w cap) ↔ Efficient g domain w cap x := by
  simp only [undominated,full complete,Efficient]

theorem exact {p : Limits} {h v : Bytes} :
    x ∈ reference g p h v w cap ↔ Efficient g (fun ts => Expands p h ts v) w cap x :=
  result (fun _ => LZ.mem_enumerate)

theorem compare {xs : List (Solution σ τ)} (complete : ∀ ts, ts ∈ paths ↔ domain ts)
    (ok : Answer g domain w cap xs) :
    x ∈ xs.map Solution.price ↔ x ∈ pareto (raw g paths w cap) := by
  rw [ok.exact,result complete]

end RCompress.LZ.Wave.Joint.Oracle
