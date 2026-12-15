import RCompress.Algorithms.Waves.DelayMenu
import RCompress.Algorithms.Waves.BandWitness

namespace RCompress.LZ.Wave.Rebase.Delay

open Policy

def restore (b : Nat) (menu : List Mode) (f : Fee) (x : Choice) : Choice :=
  ⟨x.history,x.price,mapTasks (original b menu f) x.tasks⟩

def choose (b : Nat) (ts : List Token) (menu : List Mode) (f : Fee) (budget allowed : Nat) :=
  (Folded.decidePlan ts (options b menu) (fee b menu f) budget allowed).map
    (restore b menu f)

structure Certified (h : Bytes) (ts : List Token) (menu : List Mode) (f : Fee)
    (b budget allowed : Nat) (out : Bytes) (x : Choice) : Prop where
  member : Program allowed ts (x.ops ts)
  demand_eq : demand (x.ops ts) = x.history
  cap : x.history ≤ allowed
  legal : Schedule menu (x.ops ts) x.tasks
  lag : Buffer.Meets menu x.history h (x.ops ts) x.tasks b
  price : bill f x.tasks = x.price
  met : x.price ≤ budget
  run : x.run menu h ts = some out
  minimal : ∀ xs, Program allowed ts xs → ∀ tasks, Schedule menu xs tasks →
    Buffer.Meets menu (demand xs) h xs tasks b →
    bill f tasks ≤ budget → x.history ≤ demand xs
  cheapest : ∀ xs, Program allowed ts xs → demand xs ≤ x.history → ∀ tasks,
    Schedule menu xs tasks → Buffer.Meets menu (demand xs) h xs tasks b → x.price ≤ bill f tasks

variable {p : Limits} {h out : Bytes} {ts : List Token} {b budget allowed : Nat}
    {menu : List Mode} {f : Fee} {x : Choice}

theorem restore_ok (valid : Expands p h ts out)
    (ok : Policy.Certified ts (options b menu) (fee b menu f) budget allowed x) :
    Certified h ts menu f b budget allowed out (restore b menu f x) := by
  obtain ⟨live,lag,value⟩ := up ok.schedule f
  have ready := ok.spec.read valid
  have room := Nat.le_of_eq ok.exact
  refine ⟨ok.spec,ok.exact,ok.cap,live,(Buffer.exact live room ready).mpr lag,
    value.trans ok.price,ok.affordable,live.execute ready,?_,?_⟩
  · intro ys prog tasks yes meets cost
    have ripe := (Buffer.exact yes (Nat.le_refl _) (prog.read valid)).mp meets
    obtain ⟨plan,price⟩ := down yes ripe f
    exact ok.smallest ys prog _ plan (Nat.le_trans price cost)
  · intro ys prog bound tasks yes meets
    have ripe := (Buffer.exact yes (Nat.le_refl _) (prog.read valid)).mp meets
    obtain ⟨plan,price⟩ := down yes ripe f
    exact Nat.le_trans (ok.cheapest ys prog bound _ plan) price

theorem correct (valid : Expands p h ts out) (menu : List Mode) (f : Fee)
    (b budget allowed : Nat) :
    match choose b ts menu f budget allowed with
    | none => ¬ Observed h ts menu f b budget allowed
    | some y => Certified h ts menu f b budget allowed out y := by
  rw [choose,Folded.decide_eq]
  cases eq : Policy.choose ts (options b menu) (fee b menu f) budget allowed with
  | none =>
    rw [Option.map_none]
    exact fun h => (Policy.impossible valid).mp eq ((exact valid).mp h)
  | some y =>
    rw [Option.map_some]
    exact restore_ok valid (valid_choice valid eq)

end RCompress.LZ.Wave.Rebase.Delay

namespace RCompress.LZ.Wave.Rebase.Delay

theorem width (b : Nat) (menu : List Mode) : Local.widest (options b menu) ≤ b+1 := by
  apply History.coverWidth
  intro m hit
  obtain ⟨y,_,rfl⟩ := List.mem_map.mp hit
  exact Nat.min_le_right ..

theorem probes (ts : List Token) (menu : List Mode) (f : Fee) (b budget allowed : Nat) :
    (Folded.query ts (options b menu) (fee b menu f) budget allowed).2 ≤ (b+1).log2 + 1 := by
  rw [Folded.query_eq]
  apply Policy.probes
  have top := width b menu
  have high := (Nat.log2_lt (show b+1 ≠ 0 by omega)).mp (Nat.lt_succ_self _)
  omega

end RCompress.LZ.Wave.Rebase.Delay
