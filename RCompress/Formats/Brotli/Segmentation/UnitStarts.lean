import RCompress.Formats.Brotli.Segmentation.LegalStates

namespace RCompress.Brotli.Segment

namespace Lane

def flags (op : Rewrite) (q : Nat) : Bytes → List Bool
  | [] => []
  | x::xs => decide (q = 0) :: flags op (step q (request op x)) xs

@[simp] theorem extent (op : Rewrite) (q : Nat) (xs : Bytes) :
    (flags op q xs).length = xs.length := by
  induction xs generalizing q with
  | nil => rfl
  | cons x xs ih => simp [flags,ih]

theorem splitAt (op : Rewrite) (q : Nat) (xs ys : Bytes) :
    flags op q (xs++ys) = flags op q xs ++ flags op (ending op q xs) ys := by
  induction xs generalizing q with
  | nil => rfl
  | cons x xs ih =>
    simp only [List.cons_append,flags,ih]
    rfl

theorem skipAll (op : Rewrite) {q : Nat} {xs : Bytes} (le : xs.length ≤ q) :
    flags op q xs = List.replicate xs.length false := by
  induction xs generalizing q with
  | nil => rfl
  | cons x xs ih =>
    rw [List.length_cons] at le
    have nonempty : q ≠ 0 := by omega
    rw [flags,step,ite_eq_right nonempty,decide_eq_false nonempty,ih (by omega),
      List.length_cons,List.replicate_succ]

def isolated (op : Rewrite) (p : Bytes) :=
  p ≠ [] ∧ p.length ≤ op.unit (p.headD 0)

def markers (p : Bytes) := true :: List.replicate (p.length-1) false

theorem uniqueStart {op : Rewrite} {p : Bytes} (ok : isolated op p) :
    flags op 0 p = markers p := by
  obtain ⟨x,xs,rfl⟩ := List.exists_cons_of_ne_nil ok.1
  have bound : xs.length ≤ request op x := by
    have h : xs.length+1 ≤ op.unit x := ok.2
    unfold request;omega
  rw [flags,step,ite_eq_left rfl,skipAll op bound];rfl

theorem markerSize {p : Bytes} (live : p ≠ []) : (markers p).length = p.length := by
  have := List.length_pos_iff.mpr live
  rw [markers,List.length_cons,List.length_replicate];omega

theorem remainder {op : Rewrite} {p : Bytes} (ok : isolated op p) :
    ending op 0 p = op.unit (p.headD 0)-p.length := by
  obtain ⟨x,xs,rfl⟩ := List.exists_cons_of_ne_nil ok.1
  have h : xs.length+1 ≤ op.unit x := ok.2
  simp only [ending,trace,List.map_cons,run_cons,step,↓reduceIte,List.headD_cons,List.length_cons,
    request]
  rw [skip (by rw [List.length_map];omega),List.length_map];omega

theorem framed {op : Rewrite} {p rest : Bytes} (ok : isolated op p)
    (final : p.length < op.unit (p.headD 0) → rest = []) :
    flags op 0 (p++rest) = markers p ++ flags op 0 rest := by
  rw [splitAt,uniqueStart ok,remainder ok]
  by_cases short : p.length < op.unit (p.headD 0)
  · rw [final short];rfl
  · rw [Nat.sub_eq_zero_of_le (by omega)]

end Lane

end RCompress.Brotli.Segment
