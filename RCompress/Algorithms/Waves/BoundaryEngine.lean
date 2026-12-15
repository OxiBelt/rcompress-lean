import RCompress.Algorithms.Waves.BoundaryScan

namespace RCompress.LZ.Wave.Local

structure State (w d : Nat) where
  seen : Nat
  bank : Bank w 0 d
  sizes : List (Mode × Nat)

variable {w d t : Nat} {q : State w d} {menu : List Mode} {xs : List Op}
    {x : Op} {h v : Bytes}

def start (w d : Nat) (menu : List Mode) : State w d :=
  ⟨0,Bank.init w 0 d,menu.map (·,0)⟩

def step (q : State w d) (x : Op) : State w d :=
  let (values,bank) := Bank.feed (raw w q.seen x) q.bank
  ⟨min (w-1) (q.seen+1),bank,widen w values.toArray q.sizes⟩

structure Matches (menu : List Mode) (xs : List Op) (t : Nat) (q : State w d) : Prop where
  old : q.seen = min (w-1) t
  columns : Bank.Holds xs t q.bank
  reaches : q.sizes = windows menu xs t

theorem initialState (menu : List Mode) (xs : List Op) (w d : Nat) :
    Matches menu xs 0 (start w d menu) := by
  refine ⟨by simp [start],Bank.ready ..,?_⟩
  simp [start,windows,reach]

theorem progress (valid : execute h xs = some v) (ok : ∀ m ∈ menu, Covered w d m)
    (prior : Matches menu xs t q) (hit : xs[t]? = some x) :
    Matches menu xs (t+1) (step q x) := by
  have le := (List.getElem?_eq_some_iff.mp hit).choose
  have ⟨eq,store⟩ := Bank.counted (bank := q.bank) (t := t) valid le prior.columns
  refine ⟨?_,?_,?_⟩
  · simp only [step,prior.old];omega
  · simp only [step,prior.old,cappedStart,initial _ hit]
    exact store
  · simp only [step,prior.old,cappedStart,initial _ hit,prior.reaches,eq]
    exact columns valid le ok

def after (w d : Nat) (menu : List Mode) (bs : List Op) :=
  bs.foldl step (start w d menu)

theorem checkAt (valid : execute h xs = some v) (ok : ∀ m ∈ menu, Covered w d m)
    (le : t ≤ xs.length) :
    Matches menu xs t (after w d menu (xs.take t)) := by
  induction t with
  | zero => exact initialState ..
  | succ t ih =>
    have pos : t < xs.length := le
    rw [after,List.take_succ_eq_append_getElem pos,List.foldl_append]
    exact progress valid ok (ih (by omega)) (List.getElem?_eq_getElem pos)

def packets (w d : Nat) (menu : List Mode) (parts : List (List Op)) :=
  parts.foldl (fun state part => part.foldl step state) (start w d menu)

theorem regroup (w d : Nat) (menu : List Mode) (parts : List (List Op)) :
    packets w d menu parts = after w d menu parts.flatten := by
  rw [after,List.foldl_flatten];rfl

theorem finish {parts : List (List Op)} (valid : execute h parts.flatten = some v)
    (ok : ∀ m ∈ menu, Covered w d m) :
    (packets w d menu parts).sizes = windows menu parts.flatten parts.flatten.length := by
  rw [regroup]
  have live := checkAt valid ok (Nat.le_refl _)
  rw [List.take_length] at live
  exact live.reaches

end RCompress.LZ.Wave.Local

namespace RCompress.LZ.Wave.Local

namespace Bank

variable {w j d : Nat}

theorem sameSize (b : Bank w j d) (x : Nat) :
    (feed x b).2.slots = b.slots ∧ (feed x b).2.payload = b.payload := by
  induction b generalizing x with
  | done => exact ⟨rfl,rfl⟩
  | more q rest ih =>
    have h := ih (jump q x)
    simp only [feed,slots,payload,Recent.push,Array.size_setIfInBounds,h.1,h.2,and_self]

end Bank

variable {w d : Nat} {menu : List Mode} {q : State w d}

structure Bounded (menu : List Mode) (q : State w d) : Prop where
  seen : q.seen ≤ w-1
  slots : q.bank.slots = Code.slots w d
  bits : q.bank.payload = Code.payload w d
  order : q.sizes.map Prod.fst = menu
  inside : ∀ p ∈ q.sizes, p.2 ≤ p.1.width

theorem Bounded.step (ok : Bounded menu q) (x : Op) : Bounded menu (Local.step q x) := by
  obtain ⟨_,slots,bits,order,inside⟩ := ok
  have ⟨sc,bc⟩ := Bank.sameSize q.bank (raw w q.seen x)
  refine ⟨Nat.min_le_left ..,sc.trans slots,bc.trans bits,?_,?_⟩
  · simp only [Local.step,widen,List.map_map]
    exact order
  · intro p mem
    change p ∈ widen _ _ _ at mem
    obtain ⟨⟨m,k⟩,_,rfl⟩ := List.mem_map.mp mem
    exact Nat.min_le_left ..

theorem bounded (menu : List Mode) (w d : Nat) (xs : List Op) :
    Bounded menu (after w d menu xs) := by
  have init : Bounded menu (start w d menu) := by
    obtain ⟨slots,bits⟩ := Bank.allocated (Bank.ready [] w 0 d)
    refine ⟨Nat.zero_le _,slots,bits,?_,?_⟩
    · simp only [start,List.map_map]
      exact List.map_id _
    · intro x hit
      obtain ⟨m,_,rfl⟩ := List.mem_map.mp hit
      exact Nat.zero_le _
  rw [after]
  generalize start w d menu = st at *
  induction xs generalizing st with
  | nil => exact init
  | cons x xs ih => exact ih _ (init.step x)

end RCompress.LZ.Wave.Local
