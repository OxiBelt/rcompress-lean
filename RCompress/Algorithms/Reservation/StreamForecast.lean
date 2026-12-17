import RCompress.Algorithms.Reservation.RepriceTrace

namespace RCompress.Brotli.Growth
open RCompress.LZ.Reservation RCompress.LZ.Reservation.Scheduled
open Rolling Wire

namespace Study

/-- Add allocation events, slots and write requests. Combine live and
    transient storage by maximum at a serial execution boundary. -/
def Charge.add (a b : Charge) : Charge :=
  ⟨a.grew+b.grew,a.slots+b.slots,a.writes+b.writes,max a.held b.held,max a.peak b.peak⟩

def aggregate (xs : List (Event × Charge)) := xs.foldl (fun a x => a.add x.2) zero

theorem Charge.assoc (a b c : Charge) : (a.add b).add c = a.add (b.add c) := by
  simp [Charge.add,Nat.add_assoc,Nat.max_assoc]

@[simp] theorem Charge.left (a : Charge) : zero.add a = a := by simp [Charge.add,zero]

@[simp] theorem Charge.right (a : Charge) : a.add zero = a := by simp [Charge.add,zero]

theorem collect (a : Charge) (xs : List (Event × Charge)) :
    xs.foldl (fun b x => b.add x.2) a = a.add (aggregate xs) := by
  induction xs generalizing a with
  | nil => simp [aggregate]
  | cons x xs ih =>
    rw [aggregate,List.foldl_cons,List.foldl_cons,Charge.left,ih,ih,Charge.assoc]

theorem append (xs ys : List (Event × Charge)) :
    aggregate (xs++ys) = (aggregate xs).add (aggregate ys) := by
  rw [aggregate,List.foldl_append,collect]
  rfl

def forecast (q : Settings) (rows : List (Event × Charge)) :=
  rows.foldl (fun a x => a.add (predict q x.1)) zero

theorem summed (q : Settings) (rows : List (Event × Charge)) :
    forecast q rows = aggregate (applyPolicy q rows) := by
  simp [aggregate,forecast,applyPolicy,List.foldl_map]

theorem exactTotal (a b : Strategy) (k : Nat) (ctx : ContextTables)
    (src : Sources) (ext : Bool) (parts : List Bytes) :
    forecast ⟨b,k⟩ (log ⟨a,k⟩ ctx src ext parts) =
      aggregate (log ⟨b,k⟩ ctx src ext parts) := by
  rw [summed,replay]

end Study

end RCompress.Brotli.Growth
