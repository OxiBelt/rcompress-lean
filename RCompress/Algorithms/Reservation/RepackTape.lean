import RCompress.Algorithms.TapeFront

namespace RCompress.LZ.Reservation

namespace Buffer

namespace Batch

/-- One pass over the destination. Pull only the part of the old
    ring and new output that can survive the packet boundary. -/
def repack (t : Tape) (cap : Nat) : Ring :=
  let k := min cap t.available
  let cell := fun i : Fin cap => if i.val < k then t.back (k-i.val) else 0
  ⟨Array.ofFn cell,if k = cap then 0 else k,k⟩

variable {t : Tape} {h : Bytes} {old y : Nat}

theorem placed (cap n d : Nat) (pos : 0 < d) (used : d ≤ n) :
    Ring.loc cap (if n = cap then 0 else n) d = n-d := by
  rw [Ring.loc]
  split <;> first | omega | split <;> omega

theorem restored (ok : t.Holds old h) (enough : min y h.length ≤ t.available) :
    (repack t y).Holds y h := by
  have actual := ok.bounds.2
  have eq : min y t.available = min y h.length := by omega
  refine ⟨Array.size_ofFn,?_,eq,?_⟩
  · dsimp only [repack];split <;> omega
  intro d pos valid
  change d ≤ min y t.available at valid
  simp only [Ring.read,repack,Array.size_ofFn,placed _ _ _ pos valid,
    Array.getElem?_ofFn]
  rw [dite_eq_left (by omega),ite_eq_left (by omega),
    show min y t.available-(min y t.available-d) = d by omega]
  exact ok.reach (by omega)

end Batch

end Buffer

end RCompress.LZ.Reservation
