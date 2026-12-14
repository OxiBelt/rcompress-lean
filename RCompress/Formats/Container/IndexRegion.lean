import RCompress.Formats.Container.JumpChunk

namespace RCompress.Container.Access

/-- The interval ending at the directory boundary is fixed.
    Indexed prefixes are clipped to this interval. -/
structure Region where
  data : Array UInt8
  start : Nat
  count : Nat
  fit : start+count ≤ data.size

namespace Region

def entire (a : Array UInt8) : Region := ⟨a,0,a.size,by simp⟩

def bytes (s : Region) := (s.data.toList.drop s.start).take s.count

def sample (s : Region) (n : Nat) := slice s.data s.start (min n s.count)

def advance (s : Region) (n : Nat) : Region :=
  ⟨s.data,s.start+min s.count n,s.count-n,by have := s.fit;omega⟩

def initial (s : Region) (n : Nat) : Region :=
  ⟨s.data,s.start,min n s.count,by have := s.fit;omega⟩

@[simp] theorem count_eq (s : Region) : s.bytes.length = s.count := by
  have := s.fit
  simp [bytes];omega

@[simp] theorem sample_eq (s : Region) (n : Nat) : s.sample n = s.bytes.take n := by
  rw [sample,slice_eq,bytes,List.take_take]

@[simp] theorem start_eq (s : Region) (n : Nat) :
    (s.initial n).bytes = s.bytes.take n := by
  simp [initial,bytes,List.take_take]

@[simp] theorem drop_eq (s : Region) (n : Nat) :
    (s.advance n).bytes = s.bytes.drop n := by
  by_cases lt : n ≤ s.count
  · simp only [advance,bytes,List.drop_take,List.drop_drop,Nat.min_eq_right lt]
  · rw [List.drop_eq_nil_of_le (by rw [count_eq];omega)]
    simp [advance,bytes,Nat.sub_eq_zero_of_le (by omega : s.count ≤ n)]

theorem exact {s : Region} {a b : Bytes} (eq : s.bytes = a++b) :
    (s.advance a.length).bytes = b ∧ s.sample a.length = a := by
  rw [drop_eq,sample_eq,eq,List.drop_left,List.take_left];exact ⟨rfl,rfl⟩

end Region
end RCompress.Container.Access
