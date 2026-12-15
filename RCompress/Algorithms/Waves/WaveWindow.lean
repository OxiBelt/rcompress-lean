import RCompress.Algorithms.Waves.ScheduleTable

namespace RCompress.LZ.Wave.Local.Roll
open DP

abbrev Prices := Nat → Option Nat

def value (menu : List Mode) (f : Fee) (xs : List Op) (e : Nat) : Option Nat :=
  (readAt (table menu f xs e) e).map Path.cost

def raw (f : Fee) (get : Prices) (p : Mode × Nat) :=
  if p.2 = 0 then none else (get p.2).map (· + f p.1)

def quotes (f : Fee) (get : Prices) (ages : Ages) := ages.filterMap (raw f get)
def bestPrice (f : Fee) (get : Prices) (ages : Ages) := (quotes f get ages).min?

theorem cheapest (pool : List Path) : (pool.map Path.cost).min? = (choose pool).map Path.cost := by
  by_cases h : pool = []
  · subst pool;rfl
  · obtain ⟨p,hit,low⟩ := DP.lower (p := pool.minOn Path.cost h) List.minOn_mem
    rw [hit,Option.map_some,List.min?_eq_some_iff]
    refine ⟨List.mem_map.mpr ⟨_,member hit,rfl⟩,?_⟩
    intro b mem
    obtain ⟨q,inSet,rfl⟩ := List.mem_map.mp mem
    exact Nat.le_trans low (List.apply_minOn_le_of_mem inSet)

theorem project (f : Fee) (get : Lookup) (ages : Ages) :
    bestPrice f (fun i => (get i).map Path.cost) ages =
      (costRow f get ages).map Path.cost := by
  rw [costRow,← cheapest,List.map_filterMap,bestPrice,quotes]
  congr 1
  congr 1
  funext p
  obtain ⟨m,k⟩ := p
  dsimp only [raw]
  split
  · rfl
  · cases get k <;> rfl

variable (menu : List Mode) (f : Fee) (xs : List Op)

theorem lookup {i n : Nat} (le : i ≤ n) :
    (readAt (table menu f xs n) i).map Path.cost = value menu f xs i := by
  induction le with
  | refl => rfl
  | @step j lt ih =>
    rw [readAt,table,Array.getElem?_push,DP.size,ite_eq_right (Nat.ne_of_lt (Nat.lt_succ_of_le lt))]
    exact ih

theorem zero : value menu f xs 0 = some 0 := by rfl

theorem successor (i : Nat) :
    value menu f xs (i+1) =
      bestPrice f (fun age => value menu f xs (i+1-age)) (windows menu xs (i+1)) := by
  let old := table menu f xs i
  have eq : value menu f xs (i+1) =
      (costRow f (fun k => readAt old (i+1-k)) (windows menu xs (i+1))).map Path.cost := by
    rw [row_eq,value,readAt,table,Array.getElem?_push,DP.size,ite_eq_left rfl];rfl
  rw [eq,← project,bestPrice,bestPrice,quotes,quotes]
  congr 1
  congr 1
  funext a
  rw [raw,raw]
  split
  · rfl
  · dsimp only [old]
    rw [lookup _ _ _ (by omega : i+1-a.2 ≤ i)]

end RCompress.LZ.Wave.Local.Roll

namespace RCompress.LZ.Wave.Local.Roll

structure Cache where
  slots : Recent (Option Nat)
  result : Option Nat
  deriving Repr

def init (w : Nat) : Cache := ⟨(Recent.init w none).push (some 0),some 0⟩

def push (f : Fee) (q : Cache) (ages : Ages) :=
  let price := bestPrice f (q.slots.read none) ages
  Cache.mk (q.slots.push price) price

def Holds (menu : List Mode) (f : Fee) (xs : List Op) (w t : Nat) (q : Cache) :=
  q.slots.Holds w (t+1) (fun i => value menu f xs (i-1)) ∧ q.result = value menu f xs t

variable {menu : List Mode} {f : Fee} {xs : List Op} {w t : Nat} {q : Cache}

theorem begin (menu : List Mode) (f : Fee) (xs : List Op) (w : Nat) :
    Holds menu f xs w 0 (init w) :=
  ⟨Recent.append (F := fun i => value menu f xs (i-1)) (Recent.empty ..),rfl⟩

theorem before (ok : Holds menu f xs w t q) {age : Nat} (pos : 0 < age)
    (bound : age ≤ w) (live : age ≤ t+1) :
    q.slots.read none age = value menu f xs (t+1-age) := by
  rw [ok.1.fetch _ pos bound live]
  rw [show t+1+1-age-1 = t+1-age by omega]

theorem congruent {g h : Prices} {ages : Ages} (same : ∀ p ∈ ages, p.2 ≠ 0 → g p.2 = h p.2) :
    quotes f g ages = quotes f h ages := by
  induction ages with
  | nil => rfl
  | cons a xs ih =>
    obtain ⟨hit,rest⟩ := List.forall_mem_cons.mp same
    have eq : raw f g a = raw f h a := by
      rw [raw,raw];split
      · rfl
      next no => rw [hit no]
    rw [quotes,List.filterMap_cons,eq,quotes,List.filterMap_cons]
    have tail := ih rest
    rw [quotes,quotes] at tail
    rw [tail]

theorem update (cover : ∀ m ∈ menu, m.width ≤ w)
    (ok : Holds menu f xs w t q) :
    Holds menu f xs w (t+1) (push f q (windows menu xs (t+1))) := by
  have eq : bestPrice f (q.slots.read none) (windows menu xs (t+1)) = value menu f xs (t+1) := by
    rw [successor,bestPrice,bestPrice]
    apply congrArg List.min?
    apply congruent
    intro p mem pos
    obtain ⟨m,yes,rfl⟩ := List.mem_map.mp mem
    have ⟨a,b⟩ := fits xs m (t+1)
    exact before ok (Nat.pos_of_ne_zero pos) (Nat.le_trans b (cover _ yes)) a
  simp only [Holds,push,eq]
  exact ⟨Recent.append ok.1,trivial⟩

end RCompress.LZ.Wave.Local.Roll

namespace RCompress.LZ.Wave.Local.Roll

def state (menu : List Mode) (f : Fee) (xs : List Op) :=
  let w := widest menu
  paired w (depth w) menu (init w) (push f) xs

def estimate (menu : List Mode) (f : Fee) (xs : List Op) := (state menu f xs).2.result

variable {menu : List Mode} {f : Fee} {xs : List Op} {h v : Bytes}

theorem prefixState (ok : execute h xs = some v) (menu : List Mode) (f : Fee)
    {t : Nat} (le : t ≤ xs.length) :
    let q := state menu f (xs.take t)
    Matches menu xs t q.1 ∧ Holds menu f xs (widest menu) t q.2 := by
  induction t with
  | zero => exact ⟨initialState ..,begin ..⟩
  | succ t ih =>
    obtain ⟨prev,old⟩ := ih (Nat.le_of_succ_le le)
    have here := progress ok (contains menu) prev
      (List.getElem?_eq_getElem (show t < xs.length from le))
    rw [List.take_succ_eq_append_getElem (show t < xs.length from le),state,paired,
      List.foldl_append,List.foldl_cons,List.foldl_nil]
    change _ ∧ Holds _ _ _ _ _ (push f _ (step (state menu f (xs.take t)).1 xs[t]).sizes)
    rw [here.reaches]
    exact ⟨here,update (fun _ h => (contains menu _ h).1) old⟩

theorem final (ok : execute h xs = some v) (menu : List Mode) (f : Fee) :
    (state menu f xs).2.slots.slots.size = widest menu ∧
    estimate menu f xs = (DP.solve menu f xs).map DP.Path.cost ∧
    estimate menu f xs = (oracle menu f xs).map (bill f) := by
  have h := prefixState ok menu f (Nat.le_refl _)
  rw [List.take_length] at h
  exact ⟨h.2.1.size,h.2.2,h.2.2.trans (DP.agrees ..)⟩

end RCompress.LZ.Wave.Local.Roll
