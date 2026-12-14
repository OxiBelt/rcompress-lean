import RCompress.Cost.ForecastMinimum
import RCompress.Algorithms.SixDecision

namespace RCompress.Zstd.Compact.Six
open Challenge Wire.Observation

def next (xs : Bytes) :=
  if 14 ≤ Wire.value (Wire.unpack (get xs 0 1)) % 16 then 2 else 1

def window (i n : Nat) := (List.range n).map (i+·)

def sites (xs : Bytes) :=
  window 0 1 ++ window (next xs) 3 ++ window ((layout (get xs)).getD (false,0)).2 2

theorem same {xs ys : Bytes} (eq : Agree (sites xs) xs ys) (p : Seq.Count.Rule) :
    ask p (get xs) = ask p (get ys) := by
  obtain ⟨pair,last⟩ := both.mp eq
  obtain ⟨one,two⟩ := both.mp pair
  have lead : get xs 0 1 = get ys 0 1 := first (skip one)
  have span : get xs (next xs) 3 = get ys (next xs) 3 := first (skip two)
  have header : layout (get xs) = layout (get ys) := by
    rw [layout,layout,← lead]
    rw [next] at span
    split
    next wide => rw [ite_eq_left wide] at span;rw [span]
    next short => rw [ite_eq_right short] at span;rw [span]
  rw [ask,ask,← header]
  cases hit : layout (get xs) with
  | none => rfl
  | some v =>
    obtain ⟨b,i⟩ := v
    rw [hit] at last
    have got : get xs i 2 = get ys i 2 := first (skip last)
    simp only [got]

theorem predicts {xs : Bytes} (legal : cut xs) :
    ask .firstByte (get xs) = changed xs := by
  obtain ⟨⟨h,a,r⟩,hit⟩ := Option.isSome_iff_exists.mp legal.2
  exact decision hit _

theorem six {xs : Bytes} (ok : cut xs) :
    (sites xs).length = 6 ∧ Within cut changed xs (sites xs) := by
  refine ⟨by simp [sites,window],?_⟩
  intro ys _ good seen
  rw [← predicts ok,← predicts good,same seen]

theorem optimal :
    (∀ xs, cut xs → ∃ s : List Nat, s.length = 6 ∧ Within cut changed xs s) ∧
    (∃ xs, cut xs ∧ ∀ s, Within cut changed xs s → 6 ≤ s.length) :=
  ⟨fun _ ok => ⟨_,six ok⟩,⟨_,sound _ baseline.1,fun _ => trusted_lower⟩⟩

/-- Without the promised literal cut the skipped byte can determine
    whether a rewrite is allowed. -/
theorem promise_needed :
    ∃ xs, physical xs ∧ ask .firstByte (get xs) ≠ changed xs := by
  let z := large.edit 1 0
  have good : cut large.bytes := sound _ baseline.1
  have differs : changed z.bytes ≠ changed large.bytes :=
    distinguish z (by decide +kernel)
  have hides : 1 ∉ sites large.bytes := by
    have eq : get large.bytes = large.sample := by
      funext i m;exact (large.slice i m).symm
    rw [sites,next,eq]
    decide +kernel
  refine ⟨z.bytes,space _ (by decide +kernel),?_⟩
  rw [← same (Witness.avoid (x := large) (i := 1) (b := 0) hides),predicts good]
  exact Ne.symm differs

end RCompress.Zstd.Compact.Six
