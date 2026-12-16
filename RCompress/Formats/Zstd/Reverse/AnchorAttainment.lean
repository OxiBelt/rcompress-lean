import RCompress.Formats.Zstd.Reverse.AnchorTight

namespace RCompress.Zstd.Backward.Anchor
open RCompress.Zstd.Seq

def clean (b : Repeats) : List Request → Bool
  | [] => true
  | q::qs => decide (Clear b q) && clean (Zstd.move b q.distance) qs

def Valid (qs : List Request) := ∀ q ∈ qs, 0 < q.distance

def fast (b : Repeats) (qs : List Request) :=
  if clean b qs then some (predict b qs) else none

variable {r t : Repeats} {q : Request} {qs : List Request} {v : Nat} {vs : List Nat}

theorem success (ok : Valid qs) (clear : clean r qs) :
    Realizes r qs (predict r qs) (anchor r qs) := by
  induction qs generalizing r with
  | nil => exact .nil _
  | cons q qs ih =>
    simp only [clean,Bool.and_eq_true,decide_eq_true_eq] at clear
    have ⟨step,hit⟩ := sufficient clear.1 (ok _ List.mem_cons_self)
    exact .cons step hit (ih (fun _ h => ok _ (List.mem_cons_of_mem _ h)) clear.2)

theorem head (v : Nat) (vs : List Nat) (qs : List Request) (len : vs.length = qs.length) :
    offsetPrice (v::vs) = charge qs.isEmpty v + offsetPrice vs := by
  have nil : (vs = []) = (qs = []) := by rw [← List.length_eq_zero_iff,← List.length_eq_zero_iff,len]
  simp [offsetPrice,charge,nil]

theorem forced (ok : Realizes r qs vs t) (eq : offsetPrice vs = offsetPrice (predict r qs)) :
    clean r qs ∧ t = anchor r qs := by
  induction ok with
  | nil => exact ⟨rfl,rfl⟩
  | @cons r s t q qs v vs step dist tail ih =>
    have live := envelope_step (envelope_self r) step
    rw [dist] at live
    have a := cost_mono qs.isEmpty (minimum (envelope_self r) step dist)
    have b := monotone (between live tail).1
    rw [predict,head _ _ _ tail.length,head _ _ _ (size _ _)] at eq
    have same : charge qs.isEmpty v = charge qs.isEmpty (least r q) := by omega
    obtain ⟨clear,sameState⟩ := necessary step dist same
    subst s
    have ⟨good,last⟩ := ih (by omega)
    exact ⟨by simp [clean,clear,good],last⟩

theorem exact (r : Repeats) (ok : Valid qs) :
    clean r qs ↔ ∃ vs t, Realizes r qs vs t ∧ offsetPrice vs = offsetPrice (predict r qs) := by
  constructor
  · intro h
    exact ⟨_,_,success ok h,rfl⟩
  · rintro ⟨_,_,path,eq⟩
    exact (forced path eq).1

theorem certified (ok : Valid qs) (hit : fast r qs = some vs) :
    Realizes r qs vs (anchor r qs) ∧ ∀ ws t, Realizes r qs ws t → offsetPrice vs ≤ offsetPrice ws := by
  unfold fast at hit
  split at hit
  next clear =>
    cases hit
    exact ⟨success ok clear,fun _ _ run => (bracket run).1⟩
  next => contradiction

theorem sharpen (ok : Realizes r qs vs t) :
    offsetPrice (predict r qs) + (if clean r qs then 0 else 1) ≤ offsetPrice vs := by
  have lower := (bracket ok).1
  split
  · exact lower
  next clash =>
    have ne : offsetPrice vs ≠ offsetPrice (predict r qs) := fun eq => clash (forced ok eq).1
    omega

end RCompress.Zstd.Backward.Anchor
