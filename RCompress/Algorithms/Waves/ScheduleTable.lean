import RCompress.Algorithms.Waves.BoundaryEngine
import RCompress.Algorithms.Waves.WaveFrontier

namespace RCompress.LZ.Wave.Local

abbrev Ages := List (Mode × Nat)

def combine {α : Type} {w d : Nat} (update : α → Ages → α)
    (s : State w d × α) (x : Op) : State w d × α :=
  let q := step s.1 x
  (q,update s.2 q.sizes)

def paired {α : Type} (w d : Nat) (menu : List Mode) (seed : α)
    (update : α → Ages → α) (xs : List Op) :=
  xs.foldl (combine update) (start w d menu,seed)

variable {α : Type} {w d t : Nat} {xs : List Op} {h v : Bytes} {menu : List Mode}

theorem fusion (valid : execute h xs = some v) (ok : ∀ m ∈ menu, Covered w d m)
    (seed : α) (update : α → Ages → α) (baseline : Nat → α)
    (init : baseline 0 = seed)
    (law : ∀ i, i < xs.length → update (baseline i) (windows menu xs (i+1)) = baseline (i+1))
    (fit : t ≤ xs.length) :
    paired w d menu seed update (xs.take t) =
      (after w d menu (xs.take t),baseline t) := by
  induction t with
  | zero => rw [init];rfl
  | succ t ih =>
    have l : t < xs.length := fit
    have old := ih (by omega)
    have ready := (checkAt valid ok fit).reaches
    rw [paired,List.take_succ_eq_append_getElem l,List.foldl_append]
    rw [paired] at old
    rw [old]
    have eq : after w d menu (xs.take t ++ [xs[t]]) = step (after w d menu (xs.take t)) xs[t] :=
      by rw [after,List.foldl_append];rfl
    rw [List.take_succ_eq_append_getElem l,eq] at ready
    rw [eq,List.foldl_cons,List.foldl_nil]
    simp only [combine,ready,law t l]

def costRow (f : Fee) (get : DP.Lookup) (ages : Ages) :=
  DP.choose (ages.filterMap fun (m,k) =>
    if k = 0 then none else (get k).map (DP.extend f m k))

theorem row_eq (menu : List Mode) (f : Fee) (xs : List Op) (e : Nat)
    (get : DP.Lookup) :
    costRow f (fun k => get (e-k)) (windows menu xs e) = DP.update menu f xs e get := by
  rw [costRow,windows,List.filterMap_map,DP.update]
  congr 1
  congr 1
  funext m
  simp only [Function.comp_apply,restore,DP.trial]
  have le := capped xs m e
  by_cases h : earliest xs m e < e
  · rw [ite_eq_right (show ¬reach xs m e = 0 by unfold reach;omega),ite_eq_left h,reach]
  · rw [ite_eq_left (show reach xs m e = 0 by unfold reach;omega),ite_eq_right h]

end RCompress.LZ.Wave.Local

namespace RCompress.LZ.Wave.Local

def pushCost (f : Fee) (q : DP.Table) (ages : Ages) :=
  q.push (costRow f (fun k => DP.readAt q (q.size-k)) ages)

def weighted (menu : List Mode) (f : Fee) (xs : List Op) :=
  let w := widest menu
  (paired w (depth w) menu #[some DP.first] (pushCost f) xs).2

variable {h v : Bytes} {xs : List Op}

theorem stored (ok : execute h xs = some v) (menu : List Mode) (f : Fee) :
    weighted menu f xs = DP.table menu f xs xs.length := by
  have one (i : Nat) (_ : i < xs.length) :
      pushCost f (DP.table menu f xs i) (windows menu xs (i+1)) = DP.table menu f xs (i+1) := by
    rw [pushCost,DP.size,row_eq,DP.table]
  have eq := fusion ok (contains menu) #[some DP.first] (pushCost f) (DP.table menu f xs)
    rfl one (Nat.le_refl _)
  rw [List.take_length] at eq
  exact congrArg Prod.snd eq

def frontRow {α : Type} (g : Metric α) (get : Metric.Get α) (ages : Ages) :=
  g.prune (ages.flatMap fun (m,k) =>
    if k = 0 then [] else (get k).map (fun x => g.mark x m k))

theorem propose_eq {α : Type} (g : Metric α) (menu : List Mode) (xs : List Op)
    (e : Nat) (get : Metric.Get α) :
    frontRow g (fun k => get (e-k)) (windows menu xs e) = g.prune (g.propose menu xs e get) := by
  rw [frontRow,windows,List.flatMap_map,Metric.propose]
  congr 1
  congr 1
  funext m
  simp only [restore,Metric.extend]
  by_cases h : earliest xs m e < e
  · rw [ite_eq_right (show ¬reach xs m e = 0 by unfold reach;omega),ite_eq_left h,reach]
  · rw [ite_eq_left (show reach xs m e = 0 by unfold reach;omega),ite_eq_right h]

end RCompress.LZ.Wave.Local

namespace RCompress.LZ.Wave.Local

variable {α : Type} (g : Metric α)

def pushFront (q : Metric.Table α) (ages : Ages) :=
  q.push (frontRow g (fun k => Metric.readAt q (q.size-k)) ages)

def fronts (menu : List Mode) (xs : List Op) :=
  let w := widest menu
  (paired w (depth w) menu #[g.base] (pushFront g) xs).2

theorem recovered {h v : Bytes} {xs : List Op} (ok : execute h xs = some v) (menu : List Mode) :
    fronts g menu xs = g.table menu xs xs.length := by
  have one (i : Nat) (_ : i < xs.length) :
      pushFront g (g.table menu xs i) (windows menu xs (i+1)) = g.table menu xs (i+1) := by
    rw [pushFront,Metric.size,propose_eq,Metric.table]
  have eq := fusion ok (contains menu) #[g.base] (pushFront g) (g.table menu xs)
    rfl one (Nat.le_refl _)
  rw [List.take_length] at eq
  exact congrArg Prod.snd eq

def frontier (menu : List Mode) (xs : List Op) := Metric.readAt (fronts g menu xs) xs.length

theorem exactFront {h v : Bytes} {xs : List Op} (ok : execute h xs = some v)
    (menu : List Mode) (price : α) :
    price ∈ (frontier g menu xs).map Label.price ↔ g.Efficient menu xs price := by
  rw [frontier,recovered g ok];exact g.optimal

end RCompress.LZ.Wave.Local

namespace RCompress.LZ.Wave.Local

def plan (menu : List Mode) (f : Fee) (xs : List Op) :=
  DP.readAt (weighted menu f xs) xs.length

def replay (menu : List Mode) (f : Fee) (p : Limits) (h : Bytes) (k : Nat)
    (ts : List Token) : Option Bytes :=
  if check p h.length k ts then
    let xs := program ts
    (plan menu f xs).bind fun path => perform menu h xs path.tasks
  else none

theorem exactPlan {xs : List Op} {h v : Bytes} (ok : execute h xs = some v)
    (menu : List Mode) (f : Fee) : plan menu f xs = DP.solve menu f xs := by
  rw [plan,stored ok];rfl

theorem same (menu : List Mode) (f : Fee) (p : Limits) (h : Bytes) (k : Nat) (ts : List Token) :
    replay menu f p h k ts = DP.replay menu f p h k ts := by
  rw [replay,DP.replay]
  split
  next yes =>
    obtain ⟨v,run,_⟩ := complete yes
    simp only [exactPlan (accurate run)]
  next => rfl

theorem decoder {menu : List Mode} {m : Mode} (yes : m ∈ menu) (wide : 0 < m.width)
    (f : Fee) (p : Limits) (h : Bytes) (k : Nat) (ts : List Token) :
    replay menu f p h k ts = (LZ.decode p h ts).filter (fun out => out.length ≤ k) := by
  rw [same,DP.decode yes wide,Wave.exact]

end RCompress.LZ.Wave.Local
