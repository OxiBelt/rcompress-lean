import RCompress.Algorithms.TicketPairs

namespace RCompress.Brotli.Encode.Optimal.Burst.Columns

abbrev Two := Bool × Bool
abbrev Trace := Bool × Bool × Two × Two

def twoTests (x lo hi e : Price) (within : Bool) : Two :=
  let first := le x (if within then hi else e)
  let second := if first then le x lo else le (if within then x else lo) e
  (first,second)

def test (a b c d e : Price) : Trace :=
  let dir := le c d
  let lo := if dir then c else d
  let hi := if dir then d else c
  let within := le hi e
  (dir,within,twoTests a lo hi e within,twoTests b lo hi e within)

/-- The branch information has already been computed. -/
def unpack (x lo hi e : Price) (within : Bool) (bits : Two) : Four :=
  if bits.1 then
    let y := if bits.2 then x else lo
    ⟨x,y,x,y⟩
  else if within then ⟨if bits.2 then x else e,lo,hi,lo⟩
  else
    let y := if bits.2 then lo else e
    ⟨e,y,e,y⟩

def swap (x : Four) := Four.mk x.base x.large x.small x.both

def read (a b c d e : Price) (bits : Trace) :=
  let (dir,within,one,two) := bits
  if dir then
    (unpack a c d e within one,unpack b c d e within two)
  else
    (swap (unpack a d c e within one),swap (unpack b d c e within two))

def grid (a b c d e : Price) := read a b c d e (test a b c d e)

theorem heard (x lo hi e : Price) (within : Bool) :
    unpack x lo hi e within (twoTests x lo hi e within) = compareHead x lo hi e within := by
  cases within <;> simp [unpack,compareHead,twoTests,pick] <;> split <;> simp_all

def spec (x c d e : Price) :=
  Four.mk (pick x e) (pick x (pick c e)) (pick x (pick d e)) (pick x (pick c (pick d e)))

theorem grid_eq (a b c d e : Price) : grid a b c d e = (spec a c d e,spec b c d e) := by
  by_cases h : le c d
  · simp [grid,test,h,read,heard,pattern _ _ _ _ h,spec]
  · simp [grid,test,h,read,heard,pattern _ _ _ _ (total h),swap,switched c d e h,spec]

def Four.choose (x : Four) (c d : Bool) :=
  if c then if d then x.both else x.small
  else if d then x.large else x.base

theorem choose (x c d e : Price) (i j : Bool) : (spec x c d e).choose i j =
    pick x (pick (if i then c else none) (pick (if j then d else none) e)) := by
  have absent (z : Price) : pick none z = z := by cases z <;> rfl
  cases i <;> cases j <;> simp [Four.choose,spec,absent]

end RCompress.Brotli.Encode.Optimal.Burst.Columns
