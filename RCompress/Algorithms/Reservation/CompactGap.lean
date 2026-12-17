import RCompress.Algorithms.Reservation.CompactTrace

namespace RCompress.Brotli.Growth
open RCompress.LZ.Reservation RCompress.LZ.Reservation.Scheduled
open Rolling Wire

namespace Trim
open RCompress.LZ.Reservation.Compact Study

theorem billAt (q : Settings) (w n : Nat) (lo : 0 < w) (room : w+n ≤ q.limit) :
    let rows := (observations w n).map fun e => (e,predict q e)
    aggregate rows = ⟨1,w,w+n,w,w⟩ ∧ avoided rows = n-w := by
  have endBill : (atDemand w (q.plan w)).held = w := by
    rw [Settings.plan,Settings.bound,Nat.min_eq_left (by omega)]
    exact (endpoint (q.policy.legal w)).1
  have later : min w (w+n) = w := Nat.min_eq_left (by omega)
  simp [aggregate,observations,predict,Study.bill,Buffer.Batch.work,Buffer.Batch.writes,
    Buffer.materialize,Buffer.Batch.transient,Charge.add,Study.zero,LZ.Reservation.zero,
    LZ.Reservation.empty,endBill,later,lo,avoided,excess]

theorem gap (q : Settings) (ctx : ContextTables) (src : Sources) {w : Window}
    (valid : w.Valid false) (lo : 2 ≤ w.size) {xs : Bytes} (len : xs.length = w.size)
    (ys : Bytes) (fit : w.size+ys.length ≤ q.limit) :
    let parts := sample w xs ys
    let rows := (meter q ctx src false parts).rows
    Trim.decode q ctx src false parts = some (xs++ys) ∧
      aggregate rows = ⟨1,w.size,w.size+ys.length,w.size,w.size⟩ ∧
      Trim.writes (Growth.begin q ctx src false) parts = w.size+min w.size ys.length := by
  have eq := shape q ctx src valid lo len ys fit
  have total := measuredSavings q ctx src false (sample w xs ys)
  dsimp only at total ⊢
  rw [eq] at total ⊢
  have ⟨price,delta⟩ := billAt q w.size ys.length (by omega) fit
  rw [price,delta] at total
  refine ⟨decoded q ctx src valid (by omega) ys (by omega),price,?_⟩
  dsimp only at total
  omega

/-- Unbounded additive gap in ring requests on accepted files.
    The decoder must still emit all bytes of the longer result. -/
theorem family (ctx : ContextTables) (src : Sources) (p : Strategy) (extra : Nat) :
    let q : Settings := ⟨p,2016+extra⟩
    ∃ parts out, Trim.decode q ctx src false parts = some out ∧
      out.length = 2016+extra ∧
      (aggregate (meter q ctx src false parts).rows).writes = 2016+extra ∧
      Trim.writes (Growth.begin q ctx src false) parts = 2016 := by
  intro q
  let w : Window := ⟨10,false⟩
  let xs : Bytes := List.replicate 1008 11
  let ys : Bytes := List.replicate (1008+extra) 17
  have sz : w.size = 1008 := rfl
  have a : xs.length = 1008 := List.length_replicate
  have b : ys.length = 1008+extra := List.length_replicate
  have fit : w.size+ys.length ≤ q.limit := by dsimp only [q];omega
  obtain ⟨ok,price,count⟩ := gap q ctx src (w := w) (by simp [w,Window.Valid]) (by omega)
    (a.trans sz.symm) ys fit
  refine ⟨sample w xs ys,xs++ys,ok,?_,?_,?_⟩
  · rw [List.length_append];omega
  · rw [price];dsimp only;omega
  · rw [count];omega

end Trim

end RCompress.Brotli.Growth
