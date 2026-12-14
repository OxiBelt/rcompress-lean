import RCompress.Algorithms.JoinEffect

namespace RCompress.Deflate.Splice.Align
open Wire

structure Metric where
  bytes : Nat
  shifts : Nat
  blocks : Nat
  deriving Repr, DecidableEq, Inhabited

def Metric.plus (u v : Metric) : Metric :=
  ⟨u.bytes+v.bytes,u.shifts+v.shifts,u.blocks+v.blocks⟩

def Metric.le (u v : Metric) :=
  u.bytes ≤ v.bytes ∧ u.shifts ≤ v.shifts ∧ u.blocks ≤ v.blocks

instance (u v : Metric) : Decidable (u.le v) := by unfold Metric.le;infer_instance

def metric (p : Nat) (v : Bill) :=
  Metric.mk (ceiling v.finish-p/8) v.shifts v.inserted

structure Quote where
  score : Metric
  commands : List Action
  deriving Repr, DecidableEq, Inhabited

abbrev Phase := Fin 8

def residue (n : Nat) : Phase := ⟨n%8,Nat.mod_lt _ (by decide)⟩

def halt (p : Phase) : Quote := ⟨⟨ceiling p.val,0,0⟩,[]⟩

def openAt (p : Nat) : Action → Nat
  | .direct => p
  | .fixed => p+10*ticks p
  | .stored => p+35+padding (p+3)

def added (p : Nat) : Action → Nat
  | .direct => 0
  | .fixed => ticks p
  | .stored => 1

theorem open_eq (p : Nat) (a : Action) : openAt p a = endAt p (pieces p a) := by
  cases a with
  | direct => rfl
  | fixed => exact (fixedPrice _ _).symm
  | stored => exact (rawPrice _).symm

theorem added_eq (p : Nat) (a : Action) : added p a = (pieces p a).length := by
  cases a <;> simp [added,pieces]

structure Leg where
  fee : Metric
  toPhase : Phase
  deriving Repr, BEq

def Leg.prepend (leg : Leg) (a : Action) (tail : Quote) : Quote :=
  ⟨leg.fee.plus tail.score,a::tail.commands⟩

def advance (x : Feature) (p : Phase) (a : Action) : Leg :=
  let q := openAt p.val a
  let stop := x.stop q
  ⟨⟨stop/8,if q%8 = 0 then 0 else x.weight,added p.val a⟩,residue stop⟩

def jump (p : Nat) (x : Chunk) (a : Action) :=
  endAt (endAt p (pieces p a)) x.data

theorem period (p : Nat) (a : Action) :
    menu p = menu (residue p).val ∧ pieces p a = pieces (residue p).val a := by
  have two : (p%8)%2 = p%2 := by omega
  cases a <;> simp [residue,menu,pieces,ticks,padding,two]

theorem lift (x : Chunk) (p : Nat) (a : Action) :
    let edge := advance (prepare x) (residue p) a
    edge.toPhase = residue (jump p x a) ∧
    edge.fee = ⟨jump p x a / 8 - p/8, work x (endAt p (pieces p a)), (pieces p a).length⟩ := by
  let q := (residue p).val
  let u := pieces p a
  have same : encode p u = encode q u := phase (by simp [q,residue]) _
  have start : (endAt p u)%8 = (endAt q u)%8 := by simp only [endAt,q,residue,same];omega
  have eq := phase start x.data
  simp only [advance,open_eq,stop_eq,added_eq,work,jump]
  rw [← (period p a).2]
  change residue (endAt (endAt q u) x.data) = residue (endAt (endAt p u) x.data) ∧
    Metric.mk _ _ _ = _
  have shift : endAt (endAt p u) x.data = endAt (endAt q u) x.data + 8*(p/8) := by
    simp only [endAt] at eq ⊢
    rw [eq,same]
    simp only [q,residue];omega
  simp only [u] at shift start
  rw [shift,start]
  simp [prepare,q,u,residue,Metric.mk.injEq];omega

end RCompress.Deflate.Splice.Align
