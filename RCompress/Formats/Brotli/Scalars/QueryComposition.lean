import RCompress.Formats.Brotli.Scalars.FieldConstraint

namespace RCompress.Brotli.Scalars

namespace Mask

def constraints (every : Bool) : List Bytes → List Bytes → List Mask
  | [],[] => []
  | x::xs,y::ys => check x y ::
      (if every then constraints every xs ys else if xs = ys then [] else [reject])
  | _,_ => [reject]

theorem wholeList (p : Parameter) (every : Bool) (ps qs : List Bytes) :
    (combine (constraints every ps qs)).Allows p ↔ act every (displacement p) ps = qs := by
  induction ps generalizing qs with
  | nil =>
    cases qs <;> simp [constraints,act,all,bottom]
  | cons x xs ih =>
    cases qs with
    | nil => simp [constraints,act,all,bottom]
    | cons y ys =>
      cases every with
      | false =>
        by_cases eq : xs = ys <;> simp [constraints,all,scalar,act,bottom,eq]
      | true =>
        rw [constraints,ite_eq_left rfl,all,List.forall_mem_cons,scalar,← all,ih]
        rw [mapAll,mapAll,List.map_cons,List.cons.injEq]

def compareGroups (every : Bool) (xs ys : Bytes) :=
  combine (constraints every (groups xs) (groups ys))

theorem matchesWire (p : Parameter) (every : Bool) (xs ys : Bytes) :
    (compareGroups every xs ys).Allows p ↔ wire every p xs = ys := by
  rw [compareGroups,wholeList,wire,refines]
  constructor
  · intro hit;rw [applyShift,hit,(splitCorrect _).2]
  · intro eq;rw [← eq,repartition]

theorem twoBytes :
    check [0] [1] ≠ reject ∧ check [0] [2] ≠ reject ∧
    compareGroups true [0,0] [1,2] = reject := by decide +kernel

theorem jointFailure :
    check [0] [1] ≠ reject ∧ check [192,0] [192,2] ≠ reject ∧
    compareGroups true [0,192,0] [1,192,2] = reject ∧
    (∀ p, wire true p [0,192,0] ≠ [1,192,2]) := by
  have miss : compareGroups true [0,192,0] [1,192,2] = reject := by decide +kernel
  refine ⟨by decide,by decide,miss,?_⟩
  intro p
  rw [ne_eq,← matchesWire,miss]
  exact bottom _

end Mask

end RCompress.Brotli.Scalars
