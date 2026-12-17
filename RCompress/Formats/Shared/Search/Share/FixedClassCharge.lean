import RCompress.Formats.Shared.Search.Share.ProjectClasses
import RCompress.Formats.Shared.Search.ProbeTranspose

namespace RCompress.Shared.Search.Share
open Brotli Brotli.Scalars

def fee (cost : Job → Nat) (js : List Job) := (js.map cost).sum

theorem costFilter (cost : Job → Nat) (js : List Job) (f : Family) :
    fee cost (members js f) =
      fee (fun j => if j.shape.family = f then cost j else 0) js := by
  induction js with
  | nil => rfl
  | cons j js ih =>
    simp only [fee,members] at *
    by_cases same : j.shape.family = f <;> simp [same,ih]

theorem oneTerm (fs : List Family) (f : Family) (n : Nat) (distinct : fs.Nodup) :
    (fs.map fun a => if f = a then n else 0).sum = if f ∈ fs then n else 0 := by
  induction fs with
  | nil => simp
  | cons a fs ih =>
    obtain ⟨fresh,uniq⟩ := List.nodup_cons.mp distinct
    by_cases same : f = a
    · subst f;simp [ih uniq,fresh]
    · simp [ih uniq,same]

theorem once (cost : Job → Nat) (js : List Job) :
    ((families js).map fun f => fee cost (members js f)).sum = fee cost js := by
  simp only [costFilter]
  unfold fee
  rw [Length.transpose (families js) js
    (fun f j => if j.shape.family = f then cost j else 0)]
  congr 1
  apply List.map_congr_left
  intro j h
  exact (oneTerm _ _ _ (distinct _)).trans (ite_eq_left (familyKey.mpr ⟨j,h,rfl⟩))

theorem sizeOnce (js : List Job) :
    ((families js).map fun f => (members js f).length).sum = js.length := by
  have count (xs : List Job) : fee (fun _ => 1) xs = xs.length := by
    induction xs with
    | nil => rfl
    | cons j js ih => unfold fee at *;simp [ih,Nat.add_comm]
  simpa only [count] using once (fun _ => 1) js

theorem rowsOnce (ts : Array Transform) :
    ((families (jobs ts)).map fun f => rowCount (members (jobs ts) f)).sum = ts.size :=
  (once (fun j => j.rows.length) (jobs ts)).trans (count ts)

end RCompress.Shared.Search.Share
