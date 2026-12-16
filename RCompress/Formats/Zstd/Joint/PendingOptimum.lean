import RCompress.Formats.Zstd.Joint.PendingPolicy

namespace RCompress.Zstd.Joined.Pending.Policy
open LZ LZ.Wave Schedule

def weighted (fee : Nat) (p : Nat × Nat) := p.1 + fee*p.2

def best (fee : Nat) (b : Bucket) :=
  if weighted fee (b.point 0) < weighted fee (b.point 73) then 0 else 73

theorem local_min (fee : Nat) (b : Bucket) (k : Nat) :
    weighted fee (b.point (best fee b)) ≤ weighted fee (b.point k) := by
  have splitPoint : b.point k = b.point 0 ∨ b.point k = b.point 73 := by
    by_cases h : min k 73 ≤ b.horizon
    · left;simp [Bucket.point,useMerge,h]
    · right
      have small : ¬73 ≤ b.horizon := by omega
      simp [Bucket.point,useMerge,h,small]
  unfold best
  split <;> rcases splitPoint with h|h <;> rw [h] <;> omega

def fit (fee : Nat) : List Bucket → Nat → Nat
  | [],_ => 73
  | b::bs,i => if b.horizon = i then best fee b else fit fee bs i

theorem fetch (fee : Nat) {bs : List Bucket} {b : Bucket}
    (unique : (bs.map Bucket.horizon).Nodup) (hit : b ∈ bs) :
    fit fee bs b.horizon = best fee b := by
  induction bs with
  | nil => contradiction
  | cons a as ih =>
    rw [List.map_cons,List.nodup_cons] at unique
    rw [fit]
    rcases List.mem_cons.mp hit with eq|mem
    · simp [eq]
    · have ne : a.horizon ≠ b.horizon :=
        fun eq => unique.1 (eq.symm ▸ List.mem_map_of_mem mem)
      rw [ite_eq_right ne,ih unique.2 mem]

def loss (fee : Nat) (bs : List Bucket) (f : Nat → Nat) :=
  (bs.map fun b => weighted fee (b.point (f b.horizon))).sum

theorem optimal_rule (fee : Nat) (bs : List Bucket)
    (unique : (bs.map Bucket.horizon).Nodup) (f : Nat → Nat) :
    loss fee bs (fit fee bs) ≤ loss fee bs f := by
  suffices ∀ ys : List Bucket, (∀ y ∈ ys, y ∈ bs) →
      loss fee ys (fit fee bs) ≤ loss fee ys f from this bs (fun _ h => h)
  intro ys
  induction ys with
  | nil => exact fun _ => Nat.le_refl _
  | cons y ys ih =>
    intro sub
    have rest := ih (fun z h => sub z (List.mem_cons_of_mem _ h))
    simp only [loss,List.map_cons,List.sum_cons,fetch fee unique (sub y List.mem_cons_self)]
    exact Nat.add_le_add (local_min ..) rest

theorem flat (fee k : Nat) (bs : List Bucket) :
    loss fee bs (fun _ => k) = weighted fee (price bs k) := by
  induction bs with
  | nil => simp [loss,weighted,price]
  | cons y ys ih =>
    simp only [loss,List.map_cons,List.sum_cons,weighted,price,Nat.mul_add] at *
    omega

variable (r : Request) (small : r.source.length ≤ 131072) (wide : 0 < r.width)

theorem distinct : ((workload r small wide).map Bucket.horizon).Nodup := by
  simp only [workload,List.map_map]
  change ((List.range r.source.length).map id).Nodup
  rw [List.map_id]
  exact List.nodup_range

def adapt (f : Nat → Nat) :
    Joint.Relax machine.tariff r.work.restricted r.width r.work.cap :=
  {engine r small wide direct with order := fun i => firstBack (f i) i}

theorem sameEngine (f : Nat → Nat) : adapt r small wide f = engine r small wide direct := by
  have ext (x y : Joint.Relax machine.tariff r.work.restricted r.width r.work.cap)
      (h : x.order = y.order) : x = y := by
    cases x;cases y;cases h;rfl
  exact ext _ _ (funext fun i => (Schedule.same _ _).trans (Test.same direct i).symm)

def run (f : Nat → Nat) :=
  (adapt r small wide f).search (selector r small)
    (min (Joint.span r.work.restricted) r.source.length) 0

theorem output (f : Nat → Nat) : run r small wide f = solve r direct := by
  rw [run,sameEngine,solve,dite_eq_left ⟨wide,small⟩]

end RCompress.Zstd.Joined.Pending.Policy
