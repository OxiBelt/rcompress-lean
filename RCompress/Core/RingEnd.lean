import RCompress.Algorithms.Indexed
import RCompress.Core.RingPatch

namespace RCompress.LZ.Ring

variable {w : Nat} {h h' : Bytes} {s : Ring}

theorem Holds.rebase (valid : s.Holds w h) (eq : retain w h = retain w h') : s.Holds w h' := by
  have len := congrArg List.length eq
  simp only [retain_length] at len
  refine ⟨valid.capacity,valid.cursor,valid.used.trans len,?_⟩
  intro d pos le
  rw [valid.lookup d pos le]
  have hit (x : Bytes) (fit : d ≤ min w x.length) :
      x[x.length-d]? = (retain w x)[(retain w x).length-d]? := by
    rw [retain_length,retain,List.getElem?_drop];congr 1;omega
  have := valid.used
  rw [hit h (by omega),hit h' (by omega),eq]

theorem Holds.trim (valid : s.Holds w h) : s.Holds w (retain w h) :=
  valid.rebase (by symm;simpa using retain_append w h [])

theorem reading (valid : s.Holds w h) (full : h.length = w) {y : Nat} (le : y < w) :
    s.read (w-y) = h[y]?.getD 0 := by
  have size := valid.used
  rw [valid.lookup _ (by omega) (by omega),full,Nat.sub_sub_self (Nat.le_of_lt le)]

theorem fromEnd (valid : s.Holds w h) (len : w ≤ h'.length) (eq : retain w h = retain w h') :
    s.Growing w h' :=
  ⟨by rw [Nat.min_eq_left len];exact valid.rebase eq,by intro;omega⟩

end RCompress.LZ.Ring

namespace RCompress.LZ.Rotate

def lookupCell (s : Ring) (dict : Buffer) (d k : Nat) :=
  let w := s.cells.size
  if k < w then s.read (w-k) else dict[dict.size-(d-w)+(k-w)]?.getD 0

def scratchpad (s : Ring) (dict : Buffer) (d n : Nat) (p : Plan) :=
  patch p fun y => lookupCell s dict d (label s.cells.size d (n+logical s.cells.size p.cursor y))

def finish (s : Ring) (dict : Buffer) (d n : Nat) :=
  let p := plan s.cells.size d n
  let data := scratchpad s dict d n p
  write p data s

variable {w d n : Nat} {h : Bytes} {s : Ring} {dict : Buffer}

theorem reads (old : s.Holds w h) (full : h.length = w) (dict : Buffer) (d k : Nat) :
    lookupCell s dict d k = fetch h (retain (d-w) dict.toList) k := by
  rw [lookupCell,old.capacity,fetch,full]
  split
  next inside => exact Ring.reading old full inside
  next =>
    rw [retain,Array.length_toList,List.getElem?_drop,Array.getElem?_toList]

theorem physicalEnd (old : s.Holds w h) (full : h.length = w)
    (room : 0 < w) (pos : 0 < d) (n : Nat) (dict : Buffer) {i : Nat} (le : i < w) :
    (finish s dict d n).read (w-i) =
      fetch h (retain (d-w) dict.toList) (label w d (n+i)) := by
  let p := plan w d n
  have valid : p.Valid w := (optimal room pos n).1
  have cur : s.cursor < w := by have := old.cursor;omega
  have bound := (inverse valid.1 le).1
  have back := (inverse valid.1 le).2
  let y := physical w p.cursor i
  simp only [finish,scratchpad,old.capacity]
  rw [read valid cur old.capacity le]
  split
  · rw [back,reads old full]
  next untouched =>
    have inactive : p.active y = false := Bool.eq_false_iff.mpr untouched
    have same : label w d (n+i) = y := by
      have eq := of_decide_eq_true ((exactMask pos valid.1 n bound).mp inactive)
      rwa [back] at eq
    rw [same,Ring.reading old full bound,fetch,ite_eq_left (by omega : y < h.length)]

theorem certified (old : s.Holds w h) (full : h.length = w) (room : 0 < w)
    (pos : 0 < d) (fit : d-w ≤ dict.size) (n : Nat) :
    (finish s dict d n).Holds w (result h (retain (d-w) dict.toList) d n) := by
  let older := retain (d-w) dict.toList
  let output := result h older d n
  have init : s.cursor < w := by have := old.cursor;omega
  have cur := (optimal room pos n).1.1
  have len : output.length = w+n := by simp [output,result,full]
  have size : older.length = d-w := by simp [older,Nat.min_eq_left fit]
  have endAt : (finish s dict d n).used = w := old.capacity
  refine ⟨by rw [finish,write_size,old.capacity],?_,?_,?_⟩
  · have active := (inverse init cur).1
    simp only [finish,write,old.capacity];omega
  · change _ = min w output.length
    rw [endAt,len];omega
  intro k a b
  rw [endAt] at b
  have le : w-k < w := by omega
  have cell := physicalEnd old full room pos n dict le
  rw [Nat.sub_sub_self b] at cell
  have eq := target full size pos n le
  change _ = output[output.length-k]?.getD 0
  rw [retain,List.getElem?_drop,len,show w+n-w+(w-k) = w+n-k by omega] at eq
  rw [cell,len,eq];rfl

theorem amountWritten (s : Ring) (dict : Buffer) (pos : 0 < d) (room : 0 < s.cells.size)
    (n : Nat) :
    let data := scratchpad s dict d n (plan s.cells.size d n)
    data.left.size + data.right.size = optimum s.cells.size d n := by
  exact (scratch _ _).trans (optimal room pos n).2.2.1

end RCompress.LZ.Rotate
