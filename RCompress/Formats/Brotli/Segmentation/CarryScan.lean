import RCompress.Formats.Brotli.Segmentation.VectorWords

namespace RCompress.Brotli.Segment

namespace Lane

/-- Incoming states before each table. The final transition is
    unnecessary when only the exclusive prefixes are requested. -/
def carry (d q : Nat) : List Nat → List Nat
  | [] => []
  | x::xs => q :: carry d (digit d x q) xs

def tables (op : Rewrite) (xs : Bytes) := xs.map fun x => summary op [x]

def starts (qs : List Nat) := qs.map fun q => decide (q = 0)

theorem size (d q : Nat) (ts : List Nat) : (carry d q ts).length = ts.length := by
  induction ts generalizing q with
  | nil => rfl
  | cons x xs ih => simp [carry,ih]

theorem pass (op : Rewrite) (xs : Bytes) {q : Nat} (lt : q < width op) :
    starts (carry (width op) q (tables op xs)) = flags op q xs := by
  induction xs generalizing q with
  | nil => rfl
  | cons x xs ih =>
    have next : ending op q [x] < width op := stays (valid op [x]) lt
    rw [tables,List.map_cons,← tables,carry,endState lt]
    change decide (q = 0) :: starts (carry _ (ending op q [x]) (tables op xs)) = _
    rw [ih next];rfl

theorem atIndex (op : Rewrite) (xs : Bytes) (q : Nat) (i : Nat) (lo : i < xs.length) :
    (flags op q xs)[i]? = some (decide (ending op q (xs.take i) = 0)) := by
  induction xs generalizing i q with
  | nil => contradiction
  | cons x xs ih =>
    cases i with
    | zero => rfl
    | succ i =>
      rw [flags,List.getElem?_cons_succ,ih _ _ (by simpa using lo)]
      rfl

theorem carryBound (d q : Nat) (ts : List Nat) (lt : q < d) :
    ∀ i ∈ carry d q ts, i < d := by
  induction ts generalizing q with
  | nil => simp [carry]
  | cons t ts ih =>
    rw [carry]
    exact List.forall_mem_cons.mpr ⟨lt,ih _ (indexBound (by omega) _ _)⟩

end Lane

end RCompress.Brotli.Segment
