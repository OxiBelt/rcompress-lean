import RCompress.Formats.Container.PointerRelease

namespace RCompress.Container.Placement.Batch.Grid
open Activation.Clock

def ascending (x y : Mark) := decide (x.threshold ≤ y.threshold)
def descending (x y : Stamp) := decide (y.address ≤ x.address)

def stream (cs : List Located) :=
  (firstAt cs.length cs).toList.merge (rowsAt cs.length cs).reverse descending

def column (xs : List Stamp) (i : Nat) :=
  (xs.map (fun p => Mark.mk (128^(i+1)-p.address) p.time)).filter (0 < ·.threshold)

def tree (xs : List Stamp) (i : Nat) : Nat → List Mark
  | 0 => column xs i
  | n+1 => (tree xs (i+2^n) n).merge (tree xs i n) ascending

def orderedMarks (cs : List Located) := tree (stream cs) 0 3

end RCompress.Container.Placement.Batch.Grid

namespace RCompress.Container.Placement.Batch.Grid
open Activation.Clock Builder

def Forward (cs : List Located) :=
  ((cs.filterMap Located.entry).map Entry.ptr).Pairwise (· ≤ ·)

def Decreasing (xs : List Stamp) := xs.Pairwise (fun a b => b.address ≤ a.address)

theorem forward (ps : List Piece) : Forward (rows ps) := by
  rw [Forward,rows,offsets_eq]
  exact (Placement.monotone _ _).1

theorem stream_order {cs : List Located} (ok : Forward cs) :
    Decreasing (stream cs) := by
  have row : ((rowsAt cs.length cs).reverse).Pairwise (fun a b => descending a b = true) := by
    rw [List.pairwise_reverse]
    unfold Forward at ok
    rw [← captures cs cs.length,List.pairwise_map] at ok
    simpa only [descending,decide_eq_true_eq] using ok
  have first : (firstAt cs.length cs).toList.Pairwise (fun a b => descending a b = true) := by
    cases firstAt cs.length cs <;> simp
  have h := List.pairwise_merge (le := descending) (by simp [descending];omega)
    (by simp [descending];omega) _ _ first row
  simpa only [stream,Decreasing,descending,decide_eq_true_eq] using h

theorem column_order {xs : List Stamp} (ok : Decreasing xs) (i : Nat) :
    (column xs i).Pairwise (fun a b => ascending a b = true) := by
  rw [column,List.pairwise_filter,List.pairwise_map]
  refine List.Pairwise.imp ?_ ok
  intro a b le _ _
  simp [ascending];omega

theorem tree_order {xs : List Stamp} (ok : Decreasing xs) (i n : Nat) :
    (tree xs i n).Pairwise (fun a b => ascending a b = true) := by
  induction n generalizing i with
  | zero => exact column_order ok i
  | succ n ih =>
    rw [tree]
    exact List.pairwise_merge (le := ascending) (by simp [ascending];omega)
      (by simp [ascending];omega) _ _ (ih _) (ih _)

theorem ordered {cs : List Located} (ok : Forward cs) : Ordered (orderedMarks cs) := by
  simpa only [Ordered,orderedMarks,ascending,decide_eq_true_eq] using tree_order (stream_order ok) 0 3

end RCompress.Container.Placement.Batch.Grid

namespace RCompress.Container.Placement.Batch.Grid
open Activation.Clock

theorem inputs (cs : List Located) : (stream cs).Perm (catalog cs) :=
  (List.merge_perm_append descending).trans
    (List.Perm.append_left _ (List.reverse_perm _))

theorem transpose {α β : Type} (l r : α → List β) (xs : List α) :
    (xs.flatMap l ++ xs.flatMap r).Perm (xs.flatMap fun a => l a ++ r a) := by
  induction xs with
  | nil => exact .refl _
  | cons a xs ih =>
    simp only [List.flatMap_cons,List.append_assoc]
    apply List.Perm.append_left
    have mid : (xs.flatMap l ++ (r a ++ xs.flatMap r)).Perm
        (r a ++ (xs.flatMap l ++ xs.flatMap r)) := by
      rw [← List.append_assoc,← List.append_assoc]
      exact List.Perm.append_right _ List.perm_append_comm
    exact mid.trans (List.Perm.append_left _ ih)

def block (i n : Nat) (p : Stamp) :=
  (positive (Streams.interval i n p.address)).map (fun t => Mark.mk t p.time)

theorem split (i n : Nat) :
    block i (n+n) = (fun p => block (i+n) n p ++ block i n p) := by
  funext p
  simp only [block,Streams.interval_split,positive,List.filter_append,List.map_append]

theorem one (xs : List Stamp) (i : Nat) :
    column xs i = xs.flatMap (block i 1) := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    have join : column (p::xs) i = (if 0 < 128^(i+1)-p.address then
        [Mark.mk (128^(i+1)-p.address) p.time] else []) ++ column xs i := by
      rw [column,List.map_cons,List.filter_cons]
      by_cases h : 0 < 128^(i+1)-p.address <;> simp [column,h]
    rw [join,ih,List.flatMap_cons]
    by_cases h : 0 < 128^(i+1)-p.address <;>
      simp [block,Streams.interval,Streams.jump,positive,h]

theorem distribution (xs : List Stamp) (i n : Nat) :
    (tree xs i n).Perm (xs.flatMap (block i (2^n))) := by
  induction n generalizing i with
  | zero => rw [tree,Nat.pow_zero,one]
  | succ n ih =>
    rw [tree,Nat.pow_succ,Nat.mul_two,split]
    exact (List.merge_perm_append ascending).trans
      (((ih (i+2^n)).append (ih i)).trans (transpose _ _ _))

theorem perm (cs : List Located) : (orderedMarks cs).Perm (marks (catalog cs)) := by
  have eq : block 0 (2^3) = emit := by
    funext p;rw [block,Streams.interval_eq];rfl
  have h := distribution (stream cs) 0 3
  rw [eq] at h
  exact h.trans ((inputs cs).flatMap_right _)

end RCompress.Container.Placement.Batch.Grid

namespace RCompress.Container.Placement.Batch.Grid
open Activation.Clock

/-- Charge the standard merge recursion on the exact projected keys
    compared by the two comparators. -/
def comparisons (xs : List Stamp) (i : Nat) : Nat → Nat
  | 0 => 0
  | h+1 => comparisons xs (i+2^h) h + comparisons xs i h +
    Streams.tests Streams.asc ((tree xs (i+2^h) h).map Mark.threshold)
      ((tree xs i h).map Mark.threshold)

theorem layer (xs : List Stamp) (i h : Nat) :
    comparisons xs i h ≤ h * (tree xs i h).length := by
  induction h generalizing i with
  | zero => simp [comparisons]
  | succ h ih =>
    have tests := Streams.test_bound Streams.asc
      ((tree xs (i+2^h) h).map Mark.threshold) ((tree xs i h).map Mark.threshold)
    rw [List.length_map,List.length_map] at tests
    have a := ih (i+2^h)
    have b := ih i
    rw [comparisons,tree,List.length_merge,Nat.succ_mul,Nat.mul_add h]
    omega

def initialTests (cs : List Located) :=
  Streams.tests Streams.desc ((firstAt cs.length cs).toList.map Stamp.address)
    ((rowsAt cs.length cs).reverse.map Stamp.address)

theorem initial_bound (cs : List Located) :
    initialTests cs ≤ (catalog cs).length-1 := by
  have h := Streams.test_bound Streams.desc ((firstAt cs.length cs).toList.map Stamp.address)
    ((rowsAt cs.length cs).reverse.map Stamp.address)
  rw [List.length_map,List.length_map,List.length_reverse] at h
  rw [catalog,List.length_append]
  exact h

def work (cs : List Located) := initialTests cs + comparisons (stream cs) 0 3

theorem precise (cs : List Located) :
    work cs ≤ (catalog cs).length-1 + 3*(marks (catalog cs)).length := by
  have h : comparisons (stream cs) 0 3 ≤ 3*(orderedMarks cs).length :=
    layer _ _ _
  rw [(perm cs).length_eq] at h
  exact Nat.add_le_add (initial_bound _) h

end RCompress.Container.Placement.Batch.Grid

namespace RCompress.Container.Placement.Batch.Grid
open Activation

/-- One calendar solve for as many cuts as the caller requests. -/
def schedule (cs : List Located) (b n : Nat) :=
  Clock.Cells.prices frame b n (orderedMarks cs)

end RCompress.Container.Placement.Batch.Grid

namespace RCompress.Container.Placement.Batch.Grid
open Activation

theorem schedule_eq {cs : List Located} (ok : Forward cs) (b n : Nat) :
    schedule cs b n = (List.range n).map (Clock.reference frame b (marks (catalog cs))) := by
  rw [schedule,Clock.Cells.exact frame_mono _ _ (ordered ok)]
  exact List.map_congr_left (fun i _ => Batch.perm (perm cs) _ i)

def traffic (cs : List Located) (b n : Nat) :=
  Clock.Cells.ChargeCount.all frame 0 n (Clock.Cells.start b n (orderedMarks cs))

theorem cost (cs : List Located) (b n : Nat) :
    let r := (catalog cs).length
    let e := (marks (catalog cs)).length
    let count := traffic cs b n
    work cs + count.probes ≤ r-1 + 3*e + (e+n-1) ∧
    work cs + count.probes ≤ 33*r+n ∧ count.deferred ≤ 8*r := by
  have tests := Clock.Cells.ChargeCount.horizon frame b n (orderedMarks cs)
  dsimp only at tests
  rw [(perm cs).length_eq] at tests
  have := precise cs
  have := Batch.length (catalog cs)
  dsimp only [traffic]
  omega

end RCompress.Container.Placement.Batch.Grid

namespace RCompress.Container.Placement.Batch.Grid.Trials
open Experiments.Box

def input (n gap : Nat) : List Piece :=
  (List.range n).map fun i =>
    if gap ≠ 0 && i%gap = 0 then .padding 21
    else if i%17 = 8 then metadata (.repeated false) []
    else data .whole (List.replicate (i%7) 65)

def charge (t : Template) :=
  Streams.compares t + Activation.probes Activation.frame (staticPart t) (Streams.orderedEvents t)

end RCompress.Container.Placement.Batch.Grid.Trials
