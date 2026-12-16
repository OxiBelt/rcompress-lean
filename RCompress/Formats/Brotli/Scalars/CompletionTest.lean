import RCompress.Formats.Brotli.Scalars.ClassWitness

namespace RCompress.Brotli.Scalars

namespace Mask

theorem splitWord (x y : Bytes) (valid : x ≠ []) (len : x.length = Scalars.width x)
    (equal : x.length = y.length) (p : Parameter) (xs ys : Bytes) :
    wire true p (x++xs) = y++ys ↔ (check x y).Allows p ∧ wire true p xs = ys := by
  have live : x++xs ≠ [] := by simp [valid]
  have head : Scalars.width (x++xs) = Scalars.width x := by
    cases x with
    | nil => contradiction
    | cons => rfl
  rw [wire,wire,refines,refines,applyShift,groups.eq_1 (x++xs),ite_eq_right live,head,
    ← len,List.take_left,List.drop_left,act,List.flatten_cons,ite_eq_left rfl,scalar,
    applyShift,mapAll]
  exact ⟨fun h => List.append_inj h ((extent ..).trans equal),
    fun h => by rw [h.1,h.2]⟩

theorem padTest (k : Nat) (p : Parameter) (xs ys : Bytes) :
    wire true p (List.replicate k 128 ++ xs) = List.replicate k 128 ++ ys ↔
    wire true p xs = ys := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [List.replicate_succ,List.cons_append,List.cons_append]
    change wire true p ([128] ++ _) = [128] ++ _ ↔ _
    rw [splitWord _ _ (by decide) (by decide) rfl,show check [128] [128] = any by decide,
      and_iff_right (top _)]
    exact ih

def input (a : Mask) := a.before ++ List.replicate (4-a.before.length) 128
def target (a : Mask) := a.after ++ List.replicate (4-a.before.length) 128

theorem fourBytes (a : Mask) : a.input.length = 4 ∧ a.target.length = 4 := by
  have := fullSize a
  simp only [input,target,List.length_append,List.length_replicate]
  omega

theorem prefixTest (a : Mask) (p : Parameter) (xs ys : Bytes) :
    wire true p (a.input++xs) = a.target++ys ↔ a.Allows p ∧ wire true p xs = ys := by
  obtain ⟨ne,k,len,_⟩ := fullSize a
  rw [input,target,List.append_assoc,List.append_assoc,splitWord _ _ ne k len,covers,padTest]

theorem suffixTest (a : Mask) (q : Parameter) :
    (∃ p, wire true p (a.input++(only q).before) = a.target++(only q).after) ↔ a.Allows q := by
  have endOf (p : Parameter) : wire true p (only q).before = (only q).after ↔ p = q := by
    obtain ⟨ne,k,len,_⟩ := fullSize (only q)
    have h := splitWord _ _ ne k len p [] []
    simpa only [List.append_nil,covers,pinned,show wire true p [] = [] by
      rw [wire,applyUnits,ite_eq_left rfl],and_true] using h
  simp [prefixTest,endOf]

end Mask

end RCompress.Brotli.Scalars
