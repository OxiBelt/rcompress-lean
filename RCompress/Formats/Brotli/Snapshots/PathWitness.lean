import RCompress.Formats.Brotli.Snapshots.PeakReads

namespace RCompress.Brotli.Snapshots
open Segment Segment.Lane

namespace Ordinal

namespace Peak

def argmax (f : State → Nat) (rs : List State) : State :=
  let k := maximum f rs
  (rs.find? (fun r => f r == k)).getD (0,0)

theorem best (f : State → Nat) {rs : List State} (pos : 0 < rs.length) :
    argmax f rs ∈ rs ∧ f (argmax f rs) = maximum f rs := by
  dsimp only [argmax]
  cases h : rs.find? (fun r => f r == maximum f rs) with
  | none =>
    obtain ⟨r,mem,hit⟩ := attained f pos
    exact False.elim (List.find?_eq_none.mp h _ mem (beq_iff_eq.mpr hit))
  | some r =>
    have eq := List.find?_some h
    exact ⟨List.mem_of_find?_eq_some h,beq_iff_eq.mp eq⟩

def worst (side : Side) : Nat → State → Bytes
  | 0, _ => []
  | n+1, q =>
    let rs := edges n q
    let next := argmax (choice side (peak side n) rs) rs
    pick n q next :: worst side n next

theorem constructed (side : Side) (n : Nat) {q : State} (ok : Valid q) :
    let xs := worst side n q
    xs.length = n ∧ side.price (costs n q xs) = peak side n q := by
  induction n generalizing q with
  | zero => cases side <;> simp [worst,base,costs,Side.price]
  | succ n ih =>
    let f := choice side (peak side n) (edges n q)
    let r := argmax f (edges n q)
    have h : r ∈ edges n q ∧ f r = maximum f (edges n q) := best f (branch n q).1
    obtain ⟨len,e⟩ := ih (reachable ok h.1)
    refine ⟨by rw [worst,List.length_cons,len],?_⟩
    rw [equation side n ok]
    change side.price (costs (n+1) q (pick n q r :: worst side n r)) =
      maximum f (edges n q)
    rw [←h.2]
    simp only [costs,pick_eq h.1,f,choice]
    cases side <;> simp only [Side.fee,Side.price] at e ⊢ <;> rw [e]

theorem recovered {n : Nat} {t : Table} {q : State} (ok : Sound t n) (valid : Valid q) :
    ∃ i, i < mass n q ∧ (traverse t n q i).2 = peak .decoder n q := by
  obtain ⟨len,e⟩ := constructed .decoder n valid
  let xs := worst .decoder n q
  have h : Sound t xs.length := by rwa [show xs.length = n from len]
  have bill := charged h valid
  have limit := fit h valid
  rw [show xs.length = n from len] at bill limit
  exact ⟨_,limit,bill.trans e⟩

end Peak

end Ordinal

end RCompress.Brotli.Snapshots
