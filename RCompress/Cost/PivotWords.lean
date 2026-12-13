import RCompress.Algorithms.CRCMatrix

namespace RCompress.CRC.Pivot

/-- Count data words, excluding the shared table and indexing structures. -/
def bill (n : Nat) (f : Nat → Nat → Nat) :=
  ((List.range (n+1)).map fun d => ((List.range d).map (f d)).sum).sum

def quote (p : Plan) := bill (extent p) (fun d r => (p.row d r).count)

def paidWords (c : Cache) := (c.extra.toList.map fun a =>
  (a.toList.map fun b => b.size).sum).sum

theorem bill_eq (p : Plan) : paidWords (prepare p) = quote p := by
  simp only [quote,bill,paidWords,prepare,matrix,List.toList_toArray,List.map_map,
    Function.comp_def,rows,size]

theorem monotoneSum {f g : Nat → Nat} (xs : List Nat) (ok : ∀ i ∈ xs, f i ≤ g i) :
    (xs.map f).sum ≤ (xs.map g).sum := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a as ih =>
    simp only [List.map_cons,List.sum_cons]
    exact Nat.add_le_add (ok _ List.mem_cons_self) (ih fun i mem => ok i (List.mem_cons_of_mem _ mem))

theorem bill_le {f g : Nat → Nat → Nat} (n : Nat) (ok : ∀ d r, r < d → f d r ≤ g d r) :
    bill n f ≤ bill n g := by
  apply monotoneSum
  intro d _
  exact monotoneSum _ (fun _ h => ok d _ (List.mem_range.mp h))

theorem bill_extra (f : Nat → Nat → Nat) (n m : Nat)
    (zero : ∀ d r, n < d → r < d → f d r = 0) :
    bill (n+m) f = bill n f := by
  induction m with
  | zero => rfl
  | succ m ih =>
    have gone : ((List.range (n+m+1)).map (f (n+m+1))).sum = 0 := by
      have eq : (List.range (n+m+1)).map (f (n+m+1)) =
          (List.range (n+m+1)).map (fun _ => 0) :=
        List.map_congr_left fun r mem => zero _ _ (by omega) (List.mem_range.mp mem)
      rw [eq,List.map_const',List.sum_replicate_nat,Nat.mul_zero]
    rw [← ih,show n+(m+1) = n+m+1 by omega]
    unfold bill
    rw [List.range_succ,List.map_append,List.sum_append,List.map_singleton,List.sum_singleton,gone,
      Nat.add_zero]

theorem whole (p : Plan) :
    quote p = bill p.limit (fun d r => (p.row d r).count) := by
  have eq := bill_extra (fun d r => (p.row d r).count) (extent p) (p.limit-extent p)
    (fun _ _ gt live => Nat.eq_zero_of_not_pos fun nonzero =>
      Nat.not_le_of_gt gt (needed live nonzero))
  rw [Nat.add_sub_of_le (show extent p ≤ p.limit from Nat.div_le_self ..)] at eq
  exact eq.symm

abbrev Design := Nat → Nat → List Nat

def Suits (p : Plan) (a : Design) := ∀ d r, r < d → (p.row d r).Covers (a d r)
def cost (limit : Nat) (a : Design) := bill limit fun d r => (a d r).length
def schedule (p : Plan) : Design := fun d r => (p.row d r).anchors

theorem lower {p : Plan} {a : Design} (ok : Suits p a) : quote p ≤ cost p.limit a := by
  rw [whole]
  exact bill_le _ fun d r h => RCompress.Pivot.Grid.minimum (ok d r h)

theorem achieved (p : Plan) :
    Suits p (schedule p) ∧ cost p.limit (schedule p) = quote p := by
  refine ⟨fun d r _ => (RCompress.Pivot.Grid.optimal (p.row d r)).1,?_⟩
  simp only [whole,cost,bill,schedule,RCompress.Pivot.Grid.cheap]

end RCompress.CRC.Pivot
