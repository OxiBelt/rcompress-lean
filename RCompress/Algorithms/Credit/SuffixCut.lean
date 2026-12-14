import RCompress.Algorithms.Credit.SeekReference
import RCompress.Algorithms.Credit.SpanTransfer
import RCompress.Formats.Deflate.WirePath

namespace RCompress.LZ.Credit

def amount (i : Nat) (ts : List Token) := (bill (ts.take i)).size

variable {p : Limits} {h x : Bytes} {ts : List Token}

theorem prefix_valid (ok : Expands p h ts x) (i : Nat) :
    Expands p h (ts.take i) (x.take (amount i ts)) ∧
      Expands p (h++x.take (amount i ts)) (ts.drop i) (x.drop (amount i ts)) ∧
      amount i ts ≤ x.length := by
  have all : Expands p h (ts.take i++ts.drop i) x := by rwa [List.take_append_drop]
  obtain ⟨a,b,first,next,rfl⟩ := expands_append.mp all
  rw [amount,count first,List.take_left,List.drop_left,List.length_append]
  exact ⟨first,next,Nat.le_add_right ..⟩

theorem tail_iff (ok : Expands p h ts x) (i : Nat) :
    Expands p (x.take (amount i ts)) (ts.drop i) (x.drop (amount i ts)) ↔ stop p ts ≤ i := by
  obtain ⟨_,after,len⟩ := prefix_valid ok i
  have same : (x.take (amount i ts)).length = amount i ts := by
    rw [List.length_take,Nat.min_eq_left len]
  rw [stop_eq ok,← through,Nat.zero_add]
  constructor
  · intro tail
    have := (possible.mp ⟨_,tail⟩).2.1
    rwa [same] at this
  · intro need
    change (bill (ts.drop i)).seed ≤ amount i ts at need
    have cap := (possible.mp ⟨_,after⟩).2.2
    refine renew after p rfl rfl cap ?_
    rw [suffix,same,Nat.sub_eq_zero_of_le need,show retain 0 h = [] by simp [retain],
      List.nil_append]

theorem cut_size (ok : Expands p h ts x) :
    amount (stop p ts) ts < p.window + max 1 p.maxLength := by
  rw [stop_eq ok]
  by_cases free : boundary 0 ts = 0
  · rw [free]
    change 0 < p.window + max 1 p.maxLength
    omega
  · simpa only [amount,Nat.zero_add] using within ok 0 (by omega)

theorem splice (ok : Expands p h ts x) {ys : List Token} {i : Nat} (late : stop p ts ≤ i)
    (changed : Expands p [] ys (x.take (amount i ts))) :
    Expands p [] (ys++ts.drop i) x :=
  expands_append.mpr ⟨_,_,changed,(tail_iff ok i).mpr late,(List.take_append_drop ..).symm⟩

end RCompress.LZ.Credit
