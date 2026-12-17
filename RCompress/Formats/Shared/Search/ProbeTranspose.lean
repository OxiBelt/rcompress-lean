import RCompress.Formats.Shared.Search.LengthPlan

namespace RCompress.Shared.Search
open Brotli Brotli.Scalars

namespace Length

def price (rule : Policy) (d : Dictionary) (out : Bytes) (n : Nat) (j : Job) :=
  if (band d n).size = 0 then 0 else (preparePage (band d n) n j rule).cost out

theorem zeroColumn {α : Type} (xs : List α) :
    (xs.map (fun _ => (0:Nat))).sum = 0 := by
  induction xs <;> simp_all

theorem card (rule : Policy) (d : Dictionary) (out : Bytes) (n : Nat) :
    costAt (buildAt rule d n) out = ((jobs d.transforms).map (price rule d out n)).sum := by
  unfold price
  simp only [costAt,buildAt]
  by_cases z : (band d n).size = 0
  · simp [z,zeroColumn]
  · simp [z,Function.comp_def]

theorem addColumns {β : Type} (ys : List β) (f g : β → Nat) :
    (ys.map fun j => f j + g j).sum = (ys.map f).sum + (ys.map g).sum := by
  induction ys with
  | nil => simp
  | cons j js ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    omega

theorem transpose {α β : Type} (xs : List α) (ys : List β) (f : α → β → Nat) :
    (xs.map fun i => (ys.map (f i)).sum).sum =
      (ys.map fun j => (xs.map fun i => f i j).sum).sum := by
  induction xs with
  | nil => simp [zeroColumn]
  | cons x xs ih =>
    simp only [List.map_cons,List.sum_cons,ih]
    exact (addColumns ys (f x) (fun j => (xs.map fun i => f i j).sum)).symm

def total (rule : Policy) (d : Dictionary) (out : Bytes) (ns : List Nat) :=
  (ns.map fun n => costAt (buildAt rule d n) out).sum

theorem byClass (rule : Policy) (d : Dictionary) (out : Bytes) (ns : List Nat) :
    total rule d out ns = ((jobs d.transforms).map fun j =>
      (ns.map fun n => price rule d out n j).sum).sum := by
  simp only [total,card]
  exact transpose ns _ (price rule d out)

theorem idle {rule : Policy} {d : Dictionary} {out : Bytes} {n : Nat} {j : Job}
    (skip : route j.shape out.length ≠ .exact n) : price rule d out n j = 0 := by
  simp [price,pageCharge,skip]

theorem unitPrice (d : Dictionary) (out : Bytes) (n : Nat) (j : Job) :
    price fewer d out n j ≤ j.rows.length := by
  simp only [price,pageCharge,onePrice]
  split
  · omega
  split <;> omega

end Length

end RCompress.Shared.Search
