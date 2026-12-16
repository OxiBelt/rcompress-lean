import RCompress.Formats.Zstd.Joint.KeyNormalize
import RCompress.Algorithms.Waves.PreorderPruning

namespace RCompress.Zstd.Joined.Stored.Compact.Layout.Plane
open LZ.Wave Octets

structure Job where
  store : Columns
  query : Octets
  indices : List Nat

def Job.trace (x : Job) (ps : List Plane) := levels x.store x.query ps x.indices

def bill (f : Nat → Nat) (jobs : List Job) (ps : List Plane) :=
  (jobs.map fun x => ((x.trace ps).map f).sum).sum

theorem drops (f : Nat → Nat) (jobs : List Job) (ps : List Plane) :
    bill f jobs (firsts all ps) ≤ bill f jobs ps := by
  induction jobs with
  | nil => exact Nat.le_refl _
  | cons x xs ih =>
    rw [bill,bill,List.map_cons,List.map_cons,List.sum_cons,List.sum_cons]
    exact Nat.add_le_add (additive f ps _ _ _) ih

def order (jobs : List Job) (f g : Nat → Nat) : Preference (List Plane) where
  le xs ys := bill f jobs xs ≤ bill f jobs ys ∧ bill g jobs xs ≤ bill g jobs ys
  dec _ _ := inferInstance
  refl _ := ⟨Nat.le_refl _,Nat.le_refl _⟩
  trans h k := ⟨Nat.le_trans h.1 k.1,Nat.le_trans h.2 k.2⟩

def frontier (jobs : List Job) (f g : Nat → Nat) := (order jobs f g).prune menu

theorem optimal (jobs : List Job) (f g : Nat → Nat) :
    (order jobs f g).Frontier Complete (frontier jobs f g) := by
  apply Preference.prune_ok _ (fun _ hit => complete hit)
  exact fun ps ok => ⟨_,included ok,drops f jobs ps,drops g jobs ps⟩

theorem size (jobs : List Job) (f g : Nat → Nat) :
    (frontier jobs f g).length ≤ 120 := by
  rw [← count]
  exact Preference.length ..

def compact (w n : Nat) := (n+w-1)/w

def costs (w : Nat) (jobs : List Job) (ps : List Plane) :=
  (bill id jobs ps,bill (compact w) jobs ps)

end RCompress.Zstd.Joined.Stored.Compact.Layout.Plane
