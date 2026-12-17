import RCompress.Algorithms.Reservation.FirstHit

namespace RCompress.LZ.Reservation

namespace Plan

def append (t : Table) (a : Answer) : Table :=
  t.push ⟨a.cost+t.size,a.index⟩

variable {p : Budget} {t : Table} {i count : Nat} {a : Answer}

theorem newer : (append t a).size = t.size+1 := Array.size_push ..

theorem priorRow (lt : i < t.size) : row (append t a) i = row t i := by
  rw [row,row,append,Array.getElem?_push,ite_eq_right (by omega)]

theorem finalRow : row (append t a) t.size = ⟨a.cost+t.size,a.index⟩ := by
  rw [row,append,Array.getElem?_push_size]
  rfl

theorem extend (ok : Correct p t) (early : Skipped p t.size 0 i)
    (found : Search p t i count a) (hit : a.index < t.size) :
    Correct p (append t a) := by
  intro j below
  rw [newer] at below
  by_cases prior : j < t.size
  · rw [priorRow prior]
    exact ok j prior
  have eq : j = t.size := by omega
  subst j
  obtain ⟨xs,best,cell⟩ := ok _ hit
  obtain ⟨edge,paid⟩ := found.hit hit
  have allowed := (pivot best).mp edge
  have disallow := early.trans found.skipped
  refine ⟨t.size::xs,earliest best allowed (fun u => disallow u (Nat.zero_le _)),?_⟩
  rw [finalRow,paid,cell,entry,entry,List.sum_cons,List.tail_cons,best.1.1.last]
  congr 1
  exact Nat.add_comm ..

theorem dead (pos : 0 < t.size) (early : Skipped p t.size 0 i)
    (found : Search p t i count a) (miss : ¬a.index < t.size) :
    ¬∃ xs, Valid p t.size xs := by
  rintro ⟨xs,valid⟩
  cases xs with
  | nil =>
    have z : 0 = t.size := valid.1.last
    omega
  | cons y ys =>
    have eq : y = t.size := valid.1.last
    subst y
    obtain ⟨parent,allowed⟩ := prior valid
    exact early.trans found.skipped _ (Nat.zero_le _)
      (Nat.lt_of_lt_of_le allowed.1 (Nat.le_of_not_gt miss)) ⟨_,parent,allowed⟩

end Plan

end RCompress.LZ.Reservation
