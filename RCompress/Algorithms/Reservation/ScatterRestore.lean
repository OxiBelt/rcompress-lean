import RCompress.Core.Ring

namespace RCompress.LZ.Reservation

namespace Buffer

/-- Materialize a larger destination directly. Old bytes are stored
    oldest first, and unused space is initialized but not accessible. -/
def resize (s : Ring) (capacity : Nat) : Ring :=
  let cell := fun i : Fin capacity =>
    if i.val < s.used then s.read (s.used-i.val) else 0
  ⟨Array.ofFn cell,s.used,s.used⟩

variable {s : Ring} {old y : Nat} {h : Bytes}

theorem extent (s : Ring) (y : Nat) : (resize s y).cells.size = y := Array.size_ofFn

theorem restored (ok : s.Holds old h) (all : h.length ≤ old) (more : old < y) :
    (resize s y).Holds y h := by
  have count := ok.used
  refine ⟨extent _ _,by dsimp [resize];omega,by dsimp [resize];omega,?_⟩
  intro d pos le
  change d ≤ s.used at le
  simp only [Ring.read,resize,Array.size_ofFn,Ring.loc,ite_eq_left le,Array.getElem?_ofFn]
  rw [dite_eq_left (by omega)]
  rw [ite_eq_left (by omega),show s.used-(s.used-d) = d by omega]
  exact ok.lookup d pos le

theorem padding (s : Ring) {i : Nat} (room : i < y) (unused : s.used ≤ i) :
    (resize s y).cells[i]? = some 0 := by
  simp [resize,room,Nat.not_lt_of_ge unused]

end Buffer

end RCompress.LZ.Reservation
