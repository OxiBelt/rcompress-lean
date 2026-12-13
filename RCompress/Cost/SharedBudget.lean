import RCompress.Cost.SplitCost
import RCompress.Formats.Deflate.SharedWriter

namespace RCompress.Deflate.Split.Shared
open LZ

def length (a : Cut.Grid) (i j : Nat) := a.endAt j - a.endAt i
def targets (a : Cut.Grid) (span : Nat) := visits a span (length a)

def builds (a : Cut.Grid) (span : Nat) :=
  visits a span (fun i j => length a i j + min 32768 (a.boundary i))

def starts (a : Cut.Grid) (span : Nat) :=
  ((List.range a.stop).map fun k => length a (first span a.stop (k+1)) (k+1)).sum

def rows (a : Cut.Grid) (span passes : Nat) := starts a span + passes*targets a span

theorem first_present (span stop j : Nat) :
    first span stop (j+1) ∈ Cut.sources span stop (j+1) := by
  rw [Cut.membership,first];split <;> omega

theorem lengths (a : Cut.Grid) (span j : Nat) :
    length a (first span a.stop (j+1)) (j+1) ≤
      (((Cut.schedule span a.stop).prev (j+1)).map (fun i => length a i (j+1))).sum := by
  let f := fun i => length a i (j+1)
  have mem : first span a.stop (j+1) ∈ (Cut.schedule span a.stop).prev (j+1) :=
    first_present ..
  obtain ⟨l,r,eq⟩ := List.mem_iff_append.mp mem
  rw [eq,List.map_append,List.sum_append,List.map_cons,List.sum_cons];omega

theorem sum_le (f g : Nat → Nat) (xs : List Nat) (le : ∀ i, f i ≤ g i) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons i xs ih => exact Nat.add_le_add (le i) ih

theorem chain (a : Cut.Grid) (span : Nat) :
    starts a span ≤ targets a span ∧ targets a span ≤ builds a span := by
  refine ⟨sum_le _ _ _ (lengths a span),sum_le _ _ _ ?_⟩
  intro k;exact sum_le _ _ _ (fun i => Nat.le_add_right ..)

theorem fewer (a : Cut.Grid) (span passes : Nat) :
    rows a span passes ≤ (passes+1)*builds a span := by
  obtain ⟨s,t⟩ := chain a span
  rw [rows,Nat.succ_mul,Nat.add_comm]
  exact Nat.add_le_add (Nat.mul_le_mul_left _ t) (Nat.le_trans s t)

theorem size (width slots depth span : Nat) (h xs : Bytes) (j : Nat) :
    let a := Cut.grid width h xs
    (shared (index a.data slots depth) a span j).size =
      length a (first span a.stop j) j + 1 := by
  let a := Cut.grid width h xs
  have start : first span a.stop j ≤ j := by rw [first];split <;> omega
  have cert := (index a.data slots depth).primary.certifies (a.sorted start)
    (Cut.Grid.end_ok width h xs j)
  have eq := cert.1
  rw [Cut.Grid.boundary,Cut.Grid.boundary,Nat.add_sub_add_left] at eq
  exact eq

end RCompress.Deflate.Split.Shared
