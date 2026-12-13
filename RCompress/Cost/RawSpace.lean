import RCompress.Pipeline.RawBypass

namespace RCompress.Brotli.Rolling
open Wire

theorem shortChunk (c : Cursor) (k : Nat) (xs : Bytes)
    (raw : c.suffix = []) (short : xs.length < left c.state) :
    ∃ z, c.eager k xs = some z ∧ z.suffix = [] ∧
      left z.state + xs.length = left c.state ∧
      z.state.demand = c.state.demand ∧
      z.out.size ≤ c.out.size+xs.length := by
  rw [eager_eq,← interior_eq,Cursor.interior,ite_eq_left (by simp [raw,short])]
  refine ⟨_,rfl,rfl,?_⟩
  obtain ⟨u,r,l⟩ := c
  dsimp only [Cursor.out,State.pending]
  cases u with
  | payload e b last kind =>
    cases kind <;>
      simp [left,shrink,State.stored,State.demand,Header.size,Bank.add,Bank.size,
        LZ.Tape.out_size] at short ⊢ <;> omega
  | _ => simp [left] at short

theorem clear {c d : Cursor} {k : Nat} {xs : Bytes} (hit : c.eager k xs = some d)
    (raw : aligned d.state) : d.suffix = [] := by
  rw [eager_eq] at hit
  exact clears _ hit raw

def eagerSend (k : Nat) (c : Option Delivery) (input : Bytes) : Option Delivery := do
  let d ← c
  let u ← d.cursor.eager k input
  return ⟨d.sent++u.out,u.drain⟩

def eagerAll (ctx : ContextTables) (src : Sources) (ext : Bool) (k : Nat) (parts : List Bytes) :=
  finalRaw (parts.foldl (eagerSend k) (some ⟨#[],start ctx src ext⟩))

theorem eagerAll_eq (ctx : ContextTables) (src : Sources) (ext : Bool) (k : Nat) (parts : List Bytes) :
    eagerAll ctx src ext k parts = decode ctx src ext k parts.flatten := by
  have eq : eagerSend = advanceRaw := by
    funext cap prior xs
    simp only [eagerSend,advanceRaw,eager_eq]
  rw [eagerAll,eq];exact streamed_eq ..

end RCompress.Brotli.Rolling
