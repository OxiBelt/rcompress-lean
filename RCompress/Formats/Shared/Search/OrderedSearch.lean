import RCompress.Formats.Shared.Search.EarliestBinding
import RCompress.Formats.Shared.Search.AllLengths

namespace RCompress.Shared.Search
open Brotli Brotli.Scalars

namespace Length

def shelf (rule : Policy) (n : Nat) (d : Dictionary) : Shelf :=
  let t := buildAt rule d n
  ⟨d.capacity n,askAt t⟩

def ordered (rule : Policy) (ds : List Dictionary) (n : Nat) := ds.map (shelf rule n)

theorem sound (rule : Policy) (n : Nat) {d : Dictionary} (ok : wellFormed d) :
    (shelf rule n d).Sound d n := ⟨rfl,rowMinimum ok.1 rule n⟩

theorem orderedMinimum (rule : Policy) {ds : List Dictionary}
    (ok : ∀ d ∈ ds, wellFormed d) (n : Nat) (out : Bytes) :
    Minimum (first out (ordered rule ds n)) (fun i => Static n ds i out) :=
  firstSpec _ (fun d mem => sound rule n (ok d mem)) out

def spent (rule : Policy) (n : Nat) (out : Bytes) : List Dictionary → Nat
  | [] => 0
  | d::ds =>
    let t := buildAt rule d n
    costAt t out + if (askAt t out).isSome then 0 else spent rule n out ds

def work (rule : Policy) (ds : List Dictionary) (out : Bytes) :=
  (bases.map fun n => spent rule n out ds).sum

theorem prepend (rule : Policy) (d : Dictionary) (ds : List Dictionary) (out : Bytes) :
    work rule (d::ds) out ≤ total rule d out bases + work rule ds out := by
  unfold work total
  rw [← addColumns]
  generalize bases = ns
  induction ns with
  | nil => exact Nat.le_refl _
  | cons n ns ih =>
    simp only [List.map_cons,List.sum_cons]
    refine Nat.add_le_add ?_ ih
    rw [spent]
    split <;> omega

theorem workBound {ds : List Dictionary} (ok : ∀ d ∈ ds, wellFormed d) (out : Bytes) :
    work fewer ds out ≤ 255*ds.length := by
  induction ds with
  | nil =>
    have eq : (fun n => spent fewer n out []) = fun _ => 0 := by funext n;rfl
    simp only [work,eq,zeroColumn,List.length_nil,Nat.mul_zero,Nat.le_refl]
  | cons d ds ih =>
    apply Nat.le_trans (prepend ..)
    have one := allLengths (ok _ List.mem_cons_self) out
    have tail := ih (fun e h => ok _ (List.mem_cons_of_mem _ h))
    rw [List.length_cons,Nat.mul_succ]
    omega

theorem early {ds : List Dictionary} {d : Dictionary} {n : Nat} {out : Bytes}
    {i : Nat} (rule : Policy) (well : wellFormed d) (ref : d.Ref n i out) :
    spent rule n out (d::ds) = costAt (buildAt rule d n) out := by
  have h : (askAt (buildAt rule d n) out).isSome := by
    rw [Option.isSome_iff_ne_none,ne_eq,(rowMinimum well.1 rule n out).absent,Classical.not_not]
    exact ⟨_,ref⟩
  simp only [spent,h,↓reduceIte,Nat.add_zero]

end Length

end RCompress.Shared.Search
