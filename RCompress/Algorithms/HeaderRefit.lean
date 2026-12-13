import RCompress.Algorithms.HeaderFill
import RCompress.Formats.Deflate.Trained

namespace RCompress.Deflate.Describe.Refit
open RCompress.Deflate.Dynamic PrefixCode Joint

def events (rs : List Run) := rs.map (fun r => permutation.idxOf r.symbol)

def count (rs : List Run) := Training.extent 4 19 (events rs)

def fit (rs : List Run) := close (learned 7 (count rs) (events rs))

def Supports (ds : List Nat) (rs : List Run) :=
  ∀ r ∈ rs, 0 < Raw ds r.symbol

variable {ds : List Nat} {rs : List Run} {p : Prices} {xs : List Nat} {prev : Option Nat}

theorem used_range (ok : Supports ds rs) :
    ∀ r ∈ rs, r.symbol < 19 := by
  intro r mem
  have := width_pos (ok _ mem)
  simpa [scatter] using this

theorem covered (h : Supports ds rs) :
    ∀ i ∈ events rs, 0 < width ds i := by
  intro i mem
  obtain ⟨r,hit,rfl⟩ := List.mem_map.mp mem
  rw [← price_of (used_range h r hit)]
  exact h r hit

theorem support_of_plan (ok : Plan (Raw ds) prev xs rs) : Supports ds rs := by
  induction ok with
  | empty => simp [Supports]
  | step valid _ ih => exact List.forall_mem_cons.mpr ⟨valid.1,ih⟩

theorem plan_of_support (ok : Plan p prev xs rs) (h : Supports ds rs) :
    Plan (Raw ds) prev xs rs := by
  induction ok with
  | empty => exact .empty _
  | step valid _ ih =>
    obtain ⟨first,tail⟩ := List.forall_mem_cons.mp h
    exact .step ⟨first,valid.2⟩ (ih tail)

theorem enough (h : Supports ds rs) (ok : Shape ds) :
    count rs ≤ ds.length ∧ ∀ i ∈ events rs, i < count rs := by
  have all : ∀ i ∈ events rs, i < ds.length := fun i mem => width_pos (covered h i mem)
  have needed := Training.extent_le.mpr ⟨ok.low,all⟩
  exact ⟨Nat.le_trans (Nat.min_le_right ..) needed,
    Training.extent_live (fun i m => Nat.lt_of_lt_of_le (all i m) ok.high)⟩

def extraBits (rs : List Run) := (rs.map fun r => countBits r.symbol).sum

theorem charges (h : Supports ds rs) :
    cost (Raw ds) rs = PrefixCode.bill ds (events rs) + extraBits rs := by
  induction rs with
  | nil => rfl
  | cons r rs ih =>
    obtain ⟨_,tail⟩ := List.forall_mem_cons.mp h
    rw [cost_cons,ih tail,charge,price_of (used_range h r List.mem_cons_self)]
    simp only [PrefixCode.bill,extraBits,events,List.map_cons,List.sum_cons];omega

theorem minimal (ok : Shape ds) (old : Supports ds rs) :
    Shape (fit rs) ∧ (fit rs).length ≤ ds.length ∧ Supports (fit rs) rs ∧
    cost (Raw (fit rs)) rs ≤ cost (Raw ds) rs := by
  let n := count rs
  let raw := learned 7 n (events rs)
  obtain ⟨short,enough⟩ := enough old ok
  have cap : n ≤ 2^7 := Nat.le_trans (Nat.le_trans short ok.high) (by decide)
  have ready : PM.Sparse (histogram n (events rs)) raw 7 :=
    PM.sparse_ok (by decide) (Nat.le_trans (PM.active_bound _) (by simpa))
  have len : raw.length = n := ready.size.trans (histogram_size ..)
  obtain ⟨shape,size,same⟩ := close_ok ready
    (by rw [len];exact (Training.extent_range (by decide : 4 ≤ 19) _).1)
    (by rw [len];exact Nat.le_trans short ok.high)
  have active (i : Nat) (mem : i ∈ events rs) : 0 < width raw i :=
    (ready.support i).mpr (occurrence.mpr ⟨enough i mem,mem⟩)
  have supported : Supports (fit rs) rs := by
    intro r mem
    rw [price_of (used_range old _ mem)]
    have pos := active (permutation.idxOf r.symbol) (List.mem_map.mpr ⟨r,mem,rfl⟩)
    rw [fit,same _ pos]
    exact pos
  have sum : PrefixCode.bill (fit rs) (events rs) = PrefixCode.bill raw (events rs) := by
    unfold PrefixCode.bill
    exact congrArg List.sum (List.map_congr_left fun i m => same _ (active i m))
  have oldFit : Fits ds 7 := by
    refine ⟨?_,fun _ m => Nat.le_of_lt_succ (ok.bound _ m)⟩
    rw [occupancy ok.bound,ok.complete]
    exact Nat.le_refl _
  have le := PrefixCode.optimal (by decide : 0 < 7) cap enough oldFit (covered old)
  refine ⟨shape,Nat.le_trans (Nat.le_of_eq (size.trans len)) short,supported,?_⟩
  rw [charges supported,charges old,sum]
  exact Nat.add_le_add_right le _

end RCompress.Deflate.Describe.Refit
