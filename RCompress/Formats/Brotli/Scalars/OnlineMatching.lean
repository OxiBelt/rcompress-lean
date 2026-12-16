import RCompress.Formats.Brotli.Scalars.QueryComposition

namespace RCompress.Brotli.Scalars

namespace Mask

/-- Consume one group on each side and retain just the running
    intersection. A first-only shift compares its remaining bytes. -/
def scan (every : Bool) (s : Mask) (xs ys : Bytes) : Mask :=
  if s = reject then reject
  else if xs = [] then if ys = [] then s else reject
  else if ys = [] then reject
  else
    let a := Scalars.width xs
    let b := Scalars.width ys
    let t := meet s (check (xs.take a) (ys.take b))
    if every then scan every t (xs.drop a) (ys.drop b)
    else if xs.drop a = ys.drop b then t else reject
termination_by xs.length
decreasing_by
  have := positiveWidth xs
  have nz := List.length_pos_iff.mpr (show xs ≠ [] by assumption)
  rw [List.length_drop];omega

theorem grouped (xs ys : Bytes) : groups xs = groups ys ↔ xs = ys := by
  constructor
  · intro eq
    rw [← (splitCorrect xs).2,eq,(splitCorrect ys).2]
  · exact congrArg groups

theorem steps (every : Bool) (s : Mask) (xs ys : Bytes) (p : Parameter) :
    (scan every s xs ys).Allows p ↔ s.Allows p ∧ (compareGroups every xs ys).Allows p := by
  rw [scan]
  split
  next h => simp [h,bottom]
  next live =>
    rw [compareGroups,all,groups.eq_1 xs,groups.eq_1 ys]
    by_cases x : xs = []
    · by_cases y : ys = [] <;> simp [x,y,constraints,bottom]
    by_cases y : ys = []
    · simp [x,y,constraints,bottom]
    simp only [ite_eq_right x,ite_eq_right y,constraints,List.forall_mem_cons]
    cases every with
    | false =>
      by_cases eq : xs.drop (Scalars.width xs) = ys.drop (Scalars.width ys) <;>
        simp [grouped,eq,intersection,bottom]
    | true =>
      simp only [↓reduceIte]
      rw [steps,intersection,compareGroups,all,and_assoc]
termination_by xs.length
decreasing_by
  have := positiveWidth xs
  have nz := List.length_pos_iff.mpr (show xs ≠ [] by assumption)
  rw [List.length_drop];omega

theorem scanExact (p : Parameter) (every : Bool) (xs ys : Bytes) :
    (scan every any xs ys).Allows p ↔ wire every p xs = ys := by
  rw [steps,and_iff_right (top _),matchesWire]

end Mask

end RCompress.Brotli.Scalars
