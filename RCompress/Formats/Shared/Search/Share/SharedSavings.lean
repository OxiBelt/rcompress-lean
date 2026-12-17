import RCompress.Formats.Shared.Search.Share.ThreePlans

namespace RCompress.Shared.Search.Share
open Brotli Brotli.Scalars

/-- Count affix classes actually needing this projection. -/
def clients (n : Nat) (choose : Selection) (js : List Job) (f : Family) :=
  if f.extent n = 0 then 0 else
    ((members js f).filter (fun j => decide (choose j = .project))).length

def onceFee (count charge : Nat) := if count = 0 then 0 else charge

def baseline (n : Nat) (choose : Selection) (js : List Job) (u : Family → Nat) :=
  ((families js).map fun f => clients n choose js f * u f).sum

def reserved (n : Nat) (choose : Selection) (js : List Job) (u : Family → Nat) :=
  ((families js).map fun f => onceFee (clients n choose js f) (u f)).sum

def saved (n : Nat) (choose : Selection) (js : List Job) (u : Family → Nat) :=
  ((families js).map fun f => (clients n choose js f-1)*u f).sum

theorem nonempty (n : Nat) (choose : Selection) (js : List Job) (f : Family) :
    0 < clients n choose js f ↔ 0 < f.extent n ∧ active choose (members js f) := by
  by_cases e : f.extent n = 0
  · simp [clients,e]
  · have pos := Nat.pos_of_ne_zero e
    simp [clients,e,pos,List.length_pos_iff,active,List.filter_eq_nil_iff]

theorem amortize (n : Nat) (choose : Selection) (js : List Job) (u : Family → Nat) :
    baseline n choose js u = reserved n choose js u + saved n choose js u := by
  rw [baseline,reserved,saved,← Length.addColumns]
  congr 1
  apply List.map_congr_left
  intro f _
  cases clients n choose js f with
  | zero => simp [onceFee]
  | succ k => simp [onceFee,Nat.succ_mul,Nat.add_comm]

theorem improvement (n : Nat) (choose : Selection) (js : List Job) (u : Family → Nat) :
    reserved n choose js u ≤ baseline n choose js u := by
  rw [amortize]
  exact Nat.le_add_right ..

theorem allocation (b : Bank) (n : Nat) (choose : Selection) (js : List Job)
    (metric : WordTable → Nat) (empty : metric ∅ = 0) :
    ((families js).map (fun f => metric (shared b n f choose (members js f)))).sum =
      reserved n choose js (fun f => metric (b.compile f)) := by
  unfold reserved
  congr 1
  apply List.map_congr_left
  intro f _
  simp only [shared,← nonempty,onceFee]
  by_cases e : clients n choose js f = 0
  · simp [e,empty]
  · simp [e,Nat.pos_of_ne_zero e]

theorem cells (b : Bank) (n : Nat) (choose : Selection) (js : List Job) :
    reserved n choose js (fun f => (b.compile f).size) ≤ b.size*(families js).length := by
  unfold reserved
  generalize families js = fs
  induction fs with
  | nil => simp
  | cons f fs ih =>
    rw [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ,onceFee]
    dsimp only at ih ⊢
    have := b.count f
    split <;> omega

end RCompress.Shared.Search.Share
