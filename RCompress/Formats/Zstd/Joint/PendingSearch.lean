import RCompress.Formats.Zstd.Joint.PendingEffort
import RCompress.Algorithms.Waves.PreferenceTrace

namespace RCompress.Zstd.Joined.Pending.Schedule
open LZ LZ.Wave

def test (k i : Nat) (x y : Entry) :=
  if Direct.Back.Better x.back y.back then Merge.compute k i x.code y.code else false

theorem correct (k i : Nat) (x y : Entry) :
    test k i x y ↔ (order i).le x y := by
  change test k i x y ↔ Cheaper i x.code y.code ∧ Direct.Back.Better x.back y.back
  rw [test]
  split <;> simp [*,Merge.correct]

def firstBack (k i : Nat) : Preference Entry :=
  {order i with dec := fun x y => decidable_of_iff _ (correct k i x y)}

theorem same (k i : Nat) : firstBack k i = order i := by
  have h (d : (x y : Entry) → Decidable ((order i).le x y)) :
      {order i with dec := d} = order i := by
    rw [show d = (order i).dec from Subsingleton.elim _ _]
  exact h _

def scheduled (k : Nat) (r : Request) (small : r.source.length ≤ 131072)
    (wide : 0 < r.width) :
    Joint.Relax machine.tariff r.work.restricted r.width r.work.cap :=
  {engine r small wide direct with order := firstBack k}

theorem equal (k : Nat) (r : Request) (small : r.source.length ≤ 131072)
    (wide : 0 < r.width) : scheduled k r small wide = engine r small wide direct := by
  have ext (x y : Joint.Relax machine.tariff r.work.restricted r.width r.work.cap)
      (h : x.order = y.order) : x = y := by
    cases x;cases y;cases h;rfl
  exact ext _ _ (funext fun i => (same _ _).trans (Test.same direct i).symm)

def search (k : Nat) (r : Request) :=
  if h : 0 < r.width ∧ r.source.length ≤ 131072 then
    (scheduled k r h.2 h.1).search (selector r h.2)
      (min (Joint.span r.work.restricted) r.source.length) 0
  else []

theorem output (k : Nat) (r : Request) : search k r = solve r direct := by
  unfold search solve
  split
  · rw [equal]
  · rfl

def charge (k i : Nat) (pair : Entry × Entry) :=
  if Direct.Back.Better pair.1.back pair.2.back then Merge.effort k i pair.1.code pair.2.code
  else 0

theorem probes (k i : Nat) (pair : Entry × Entry) :
    charge k i pair ≤ min 73 (Merge.directCost i pair.1.code pair.2.code) := by
  unfold charge
  split
  · exact Merge.bound ..
  · exact Nat.zero_le _

def ordinary (i : Nat) (pair : Entry × Entry) := Merge.directCost i pair.1.code pair.2.code

theorem aggregate (k i : Nat) (pairs : List (Entry × Entry)) :
    (pairs.map (charge k i)).sum ≤ min (73 * pairs.length) (pairs.map (ordinary i)).sum := by
  induction pairs with
  | nil => exact Nat.zero_le _
  | cons p ps ih =>
    have h := probes k i p
    change charge k i p ≤ min 73 (ordinary i p) at h
    simp only [List.map_cons,List.sum_cons,List.length_cons,Nat.mul_succ]
    omega

theorem row (k i : Nat) (xs : List Entry) :
    let calls := ((firstBack k i).audit xs).2
    (calls.map (charge k i)).sum ≤
      min (73 * (order i).cost xs) (calls.map (ordinary i)).sum := by
  rw [same]
  dsimp only
  rw [← ((order i).report xs).2]
  exact aggregate ..

end RCompress.Zstd.Joined.Pending.Schedule
