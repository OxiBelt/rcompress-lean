import RCompress.Algorithms.Reservation.RepackTape

namespace RCompress.LZ.Reservation

namespace Buffer

namespace Batch

structure Traffic where
  history : Nat
  incoming : Nat
  zeros : Nat
  deriving Repr, DecidableEq

def amounts (t : Tape) (cap : Nat) : Traffic :=
  let n := min cap t.available
  ⟨n-t.out.size,min n t.out.size,cap-n⟩

theorem split (t : Tape) (cap : Nat) :
    let a := amounts t cap
    a.history + a.incoming + a.zeros = cap ∧
    a.history ≤ t.base.used ∧ a.incoming ≤ t.out.size ∧
    (cap ≤ t.out.size → a.history = 0 ∧ a.zeros = 0) := by
  dsimp only [amounts,Tape.available]
  omega

/-- The three consecutive ranges correspond to the sources in
    destination order, including unused slots in the last range. -/
theorem fromSource (t : Tape) {cap i : Nat} (room : i < cap) :
    let a := amounts t cap
    (repack t cap).cells[i]? =
      if i < a.history then some (t.base.read (a.history-i))
      else if i < a.history+a.incoming then
        t.out[t.out.size-a.incoming+(i-a.history)]?
      else some 0 := by
  dsimp only [repack,amounts]
  rw [Array.getElem?_ofFn,dite_eq_left room]
  simp only
  generalize min cap t.available = n
  by_cases old : i < n-t.out.size
  · rw [ite_eq_left (by omega : i < n),ite_eq_left old,Tape.back,
      ite_eq_right (by omega),show n-i-t.out.size = n-t.out.size-i by omega]
  · rw [ite_eq_right old]
    by_cases live : i < n
    · rw [ite_eq_left live,ite_eq_left (by omega),Tape.back,ite_eq_left (by omega)]
      have eq : t.out.size-(n-i) =
          t.out.size-min n t.out.size+(i-(n-t.out.size)) := by omega
      rw [eq,Array.getElem?_eq_getElem (by omega)]
      rfl
    · rw [ite_eq_right live,ite_eq_right (by omega)]

end Batch

end Buffer

end RCompress.LZ.Reservation
