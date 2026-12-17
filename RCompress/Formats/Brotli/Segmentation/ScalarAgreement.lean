import RCompress.Formats.Brotli.Segmentation.PrefixBudget
import RCompress.Formats.Brotli.Scalars.ShiftAction

namespace RCompress.Brotli.Segment

namespace Lane

def prefixFlags (op : Rewrite) (q : Nat) (xs : Bytes) :=
  starts (parallel (width op) q (tables op xs))

theorem maskEq (op : Rewrite) (xs : Bytes) {q : Nat} (lt : q < width op) :
    prefixFlags op q xs = flags op q xs := by
  rw [prefixFlags,parallel_eq lt,pass op xs lt]

def vector (op : Rewrite) (every : Bool) (xs : Bytes) :=
  render op every xs.toArray (prefixFlags op 0 xs).toArray

theorem exact (op : Rewrite) (every : Bool) (xs : Bytes) :
    vector op every xs = applyUnits op every xs :=
  scalar (maskEq op xs (widthPos op))

theorem shift {p : Scalars.Parameter} (every : Bool) (xs ys : Bytes) :
    vector (.shift p.val) every xs = ys ↔
      Scalars.Rewrites every (Scalars.displacement p) xs ys := by
  rw [exact,Scalars.grammar]

/-- For a first-only command the first group is known to start at
    zero, so there is no need to build interior boundary flags. -/
def leading (op : Rewrite) (xs : Bytes) :=
  let k := amount op xs
  emit op false true (xs.take k) ++ xs.drop k

theorem leadingEq (op : Rewrite) (xs : Bytes) :
    leading op xs = applyUnits op false xs := by
  by_cases empty : xs = []
  · subst xs
    have pos : 0 ≠ amount op [] := Nat.ne_of_lt (op.unit_bounds _).1
    simp [leading,emit,pos,applyUnits]
  obtain ⟨p,r,e,ok,_⟩ := decompose op empty
  rw [e,leading,ok.slice.1,ok.slice.2]
  exact (ok.execute false true).symm

def dispatch (op : Rewrite) (every : Bool) (xs : Bytes) :=
  if every then vector op true xs else leading op xs

theorem equivalent (op : Rewrite) (every : Bool) (xs : Bytes) :
    dispatch op every xs = applyUnits op every xs := by
  cases every <;> simp [dispatch,leadingEq,exact]

theorem widthBound (op : Rewrite) (xs : Bytes) :
    (xs.take (amount op xs)).length ≤ 4 := by
  rw [List.length_take]
  exact Nat.le_trans (Nat.min_le_left ..) (op.unit_bounds _).2

end Lane

end RCompress.Brotli.Segment
