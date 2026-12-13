import RCompress.Algorithms.CutTable
import RCompress.Reference.Stream

namespace RCompress.Cut
open LZ

structure Schedule where
  prev : Nat → List Nat
  bound : Nat
  earlier : ∀ j i, i ∈ prev j → i < j
  neighbor : ∀ j, j ∈ prev (j+1)
  limit : ∀ j, (prev j).length ≤ bound

def sources (span stop j : Nat) :=
  let m := min j (max 1 span)
  let recent := List.range' (j-m) m
  if j = stop ∧ m < j then 0 :: recent else recent

theorem membership (span stop i j : Nat) :
    i ∈ sources span stop j ↔
    i < j ∧ (j ≤ i+max 1 span ∨ (j = stop ∧ i = 0)) := by
  unfold sources
  dsimp only
  split
  · simp only [List.mem_cons,List.mem_range',Nat.one_mul]
    constructor
    · rintro (rfl|⟨k,h,e⟩) <;> omega
    · rintro ⟨lt,h⟩
      by_cases eq : i = 0
      · exact .inl eq
      exact .inr ⟨i-(j-min j (max 1 span)),by omega,by omega⟩
  · simp only [List.mem_range',Nat.one_mul]
    constructor
    · rintro ⟨k,h,e⟩;omega
    · rintro ⟨lt,h⟩
      exact ⟨i-(j-min j (max 1 span)),by omega,by omega⟩

/-- At most span immediate predecessors plus a direct origin edge at
    the last cut. The direct edge makes a single piece attainable. -/
def schedule (span stop : Nat) : Schedule where
  prev := sources span stop
  bound := max 1 span+1
  earlier j i h := ((membership _ _ i j).mp h).1
  neighbor j := (membership ..).mpr ⟨by omega,Or.inl (by omega)⟩
  limit j := by
    unfold sources;dsimp only;split <;> simp only [List.length_cons,List.length_range'] <;> omega

theorem direct (span stop : Nat) (pos : 0 < stop) : 0 ∈ (schedule span stop).prev stop :=
  (membership ..).mpr ⟨pos,.inr ⟨rfl,rfl⟩⟩

structure Grid where
  data : Array UInt8
  base : Nat
  size : Nat
  width : Nat

def grid (width : Nat) (h xs : Bytes) : Grid :=
  ⟨(h++xs).toArray,h.length,xs.length,max 1 width⟩

def Grid.endAt (a : Grid) (i : Nat) := min (i*a.width) a.size
def Grid.boundary (a : Grid) (i : Nat) := a.base+a.endAt i
def Grid.stop (a : Grid) := (a.size-1)/a.width+1

def Grid.previous (a : Grid) (window i : Nat) : Bytes :=
  let j := a.boundary i
  (a.data.extract (j-window) j).toList

def Grid.part (a : Grid) (i j : Nat) : Bytes :=
  (a.data.extract (a.boundary i) (a.boundary j)).toList

def before (width : Nat) (xs : Bytes) (i : Nat) :=
  xs.take (min (i*(max 1 width)) xs.length)

variable {i j : Nat}

theorem last (width : Nat) (h xs : Bytes) :
    before width xs (grid width h xs).stop = xs := by
  have pos : 0 < max 1 width := by omega
  have r := Nat.mod_lt (xs.length-1) pos
  have e := Nat.div_add_mod' (xs.length-1) (max 1 width)
  apply List.take_of_length_le
  rw [Grid.stop,grid];dsimp
  rw [Nat.succ_mul];omega

theorem history (width window : Nat) (h xs : Bytes) (i : Nat) :
    (grid width h xs).previous window i = retain window (h ++ before width xs i) := by
  let n := min (i*max 1 width) xs.length
  have le : n ≤ xs.length := Nat.min_le_right ..
  change ((h++xs).toArray.extract (h.length+n-window) (h.length+n)).toList =
    retain window (h ++ xs.take n)
  rw [Array.toList_extract,List.extract_eq_drop_take',List.toList_toArray,List.take_add,
    List.take_left,List.drop_left,retain,List.length_append,List.length_take,Nat.min_eq_left le]

theorem previous_bound (width window : Nat) (h xs : Bytes) (i : Nat) :
    ((grid width h xs).previous window i).length ≤ window := by rw [history,retain_length];omega

theorem partition (width : Nat) (h xs : Bytes) (lt : i ≤ j) :
    before width xs i ++ (grid width h xs).part i j = before width xs j := by
  let a := min (i*max 1 width) xs.length
  let b := min (j*max 1 width) xs.length
  have le : a ≤ b := by
    have := Nat.mul_le_mul_right (max 1 width) lt;unfold a b;omega
  change xs.take a ++ ((h++xs).toArray.extract (h.length+a) (h.length+b)).toList = xs.take b
  rw [Array.toList_extract,List.extract_eq_take_drop,List.toList_toArray,
    Nat.add_sub_add_left,← List.drop_drop,List.drop_left,← List.take_add,Nat.add_sub_of_le le]

theorem piece_length (width : Nat) (h xs : Bytes) (lt : i ≤ j) :
    ((grid width h xs).part i j).length ≤ (j-i) * max 1 width := by
  have e := congrArg List.length (partition width h xs lt)
  rw [List.length_append,before,before,List.length_take,List.length_take] at e
  rw [Nat.sub_mul]
  omega

end RCompress.Cut
