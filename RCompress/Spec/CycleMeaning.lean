import RCompress.Spec.CycleLabel
import RCompress.Algorithms.Periodic
import RCompress.Reference.Stream

namespace RCompress.LZ.Rotate

/-- Interpret an original cell or an external position as a byte.
    Labels independent of the byte values let us quantify over all inputs. -/
def fetch (h older : Bytes) (k : Nat) :=
  if k < h.length then h[k]?.getD 0 else older[k-h.length]?.getD 0

def result (h older : Bytes) (d n : Nat) :=
  h ++ periodic (older++h) d n

variable {w d n x i : Nat} {h older : Bytes}

theorem lookup (full : h.length = w) (size : older.length = d-w) (pos : 0 < d)
    (le : x < w+n) :
    (result h older d n)[x]? = some (fetch h older (label w d x)) := by
  have small := Nat.mod_lt (x-w) pos
  rw [result,label,fetch]
  split
  next early =>
    have fits : x < h.length := by omega
    rw [List.getElem?_append_left fits,ite_eq_left fits,List.getElem?_eq_getElem fits];rfl
  next late =>
    rw [List.getElem?_append_right (by omega),full,periodic_read (by omega),lane,origin,
      List.length_append,size,full]
    dsimp only
    split
    next ext =>
      rw [ite_eq_right (by omega : ¬w+(x-w)%d < w),
        show d-w+w-d+(x-w)%d = (x-w)%d by omega,Nat.add_sub_cancel_left,
        List.getElem?_append_left (by omega),List.getElem?_eq_getElem (by omega)]
    next localData =>
      have here : w-(d-(x-w)%d) < w := by omega
      rw [ite_eq_left here,List.getElem?_append_right (by omega),
        show d-w+w-d+(x-w)%d-older.length = w-(d-(x-w)%d) by omega,
        List.getElem?_eq_getElem (by omega)]

theorem target (full : h.length = w) (size : older.length = d-w) (pos : 0 < d)
    (n : Nat) (room : i < w) :
    (retain w (result h older d n))[i]? = some (fetch h older (label w d (n+i))) := by
  rw [retain,List.getElem?_drop]
  have len : (result h older d n).length-w = n := by simp [result,full]
  rw [len];exact lookup full size pos (by omega)

end RCompress.LZ.Rotate
