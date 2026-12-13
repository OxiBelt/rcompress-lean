import RCompress.Spec.PullSchedule

namespace RCompress.Brotli.Rolling
open LZ

/-- A realized prefix (including the command's literal insertion)
    followed by the checked effect, which may be periodic. -/
structure Bundle where
  first : Buffer
  tail : Source
  deriving Repr, BEq

namespace Bundle

def bytes (x : Bundle) := x.first.toList++x.tail.bytes
def size (x : Bundle) := x.first.size+x.tail.size

def get (x : Bundle) (off count : Nat) :=
  let front := x.first.extract off (off+count)
  let need := count-front.size
  if need = 0 then front
  else front ++ x.tail.buffer (off-x.first.size) need

def pull (x : Bundle) (off quota : Nat) := x.get off (min quota (x.size-off))

theorem length (x : Bundle) : x.bytes.length = x.size := by simp [bytes,size,Source.exactSize]

variable {x : Bundle} {off count : Nat}

theorem slice (x : Bundle) (off count : Nat) :
    (x.first.extract off (off+count)).toList = (x.first.toList.drop off).take count := by
  rw [Array.toList_extract,List.extract_eq_take_drop,Nat.add_sub_cancel_left]

theorem portion (fit : off+count ≤ x.size) :
    (x.get off count).toList = (x.bytes.drop off).take count := by
  let front := x.first.extract off (off+count)
  have len : front.size = min count (x.first.size-off) := by
    rw [← Array.length_toList,slice,List.length_take,List.length_drop,Array.length_toList]
  have amount : off-x.first.size+(count-front.size) ≤ x.tail.size := by
    unfold size at fit;omega
  have part : (x.bytes.drop off).take count =
      front.toList ++ (x.tail.bytes.drop (off-x.first.size)).take (count-front.size) := by
    rw [bytes,List.drop_append,List.take_append,List.length_drop,
      Array.length_toList (xs := x.first)]
    have eq : count-(x.first.size-off) = count-front.size := by omega
    rw [eq]
    simp [front]
  rw [part,get]
  split
  next zero =>
    have no : count-front.size = 0 := zero
    rw [no,List.take_zero,List.append_nil]
  next => rw [Array.toList_append,Source.emit,Source.portion _ _ _ amount]

theorem pull_eq (ready : off ≤ x.size) (q : Nat) :
    (x.pull off q).toList = (x.bytes.drop off).take q := by
  rw [pull,portion (by omega)]
  by_cases small : q ≤ x.size-off
  · rw [Nat.min_eq_left small]
  · rw [Nat.min_eq_right (by omega),List.take_of_length_le (by simp [length]),
      List.take_of_length_le (by simp [length];omega)]

theorem bounded (ready : off ≤ x.size) (q : Nat) :
    (x.pull off q).size = min q (x.size-off) := by
  rw [← Array.length_toList,pull_eq ready,List.length_take,List.length_drop,length]

theorem progress (ready : off < x.size) {q : Nat} (pos : 0 < q) :
    0 < (x.pull off q).size ∧ off+(x.pull off q).size ≤ x.size ∧
      ((x.pull off q).size = q ∨ off+(x.pull off q).size = x.size) := by
  rw [bounded (Nat.le_of_lt ready)];omega

end Bundle
end RCompress.Brotli.Rolling
