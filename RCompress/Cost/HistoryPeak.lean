import RCompress.Spec.LiveHistories
import RCompress.Experiments.RecentSharp

namespace RCompress.Brotli.Encode.Cache

def Shape.level (s : Shape) :=
  s.newest.val + s.prior.val + s.older.val +
    (if 0 < s.older.val then 2 else if 0 < s.prior.val then 1 else 0)

theorem next_level (s : Shape) (b : Bool) : (s.tick b).level ≤ s.level+1 := by
  have table : ∀ i : Fin 24, ∀ b : Bool, ((shape i).tick b).level ≤ (shape i).level+1 :=
    by decide +kernel
  simpa only [shape_rank] using table s.rank b

theorem lower_level (v : Live) (ps : List Phrase) :
    (v.scan ps).allowed.level ≤ v.allowed.level + ps.length := by
  induction ps generalizing v with
  | nil => exact Nat.le_refl _
  | cons q ps ih =>
    have h : (v.next q).allowed.level ≤ v.allowed.level+1 := by
      cases q with
      | tail => exact Nat.le_succ _
      | back => exact next_level ..
    change ((v.next q).scan ps).allowed.level ≤ _
    rw [List.length_cons]
    have := ih (v.next q);omega

def prefixRun (s : Shape) :=
  List.replicate s.older.val (Phrase.back [] 4 2) ++
  List.replicate (s.prior.val+1) (.back [] 6 2) ++
  List.replicate (s.newest.val+1) (.back [] 8 2)

theorem attainable (s : Shape) :
    ((initial {}).scan (prefixRun s)).allowed = s ∧ (prefixRun s).length ≤ 8 := by
  have all : ∀ k : Fin 24,
      ((initial {}).scan (prefixRun (shape k))).allowed = shape k ∧
        (prefixRun (shape k)).length ≤ 8 := by decide +kernel
  simpa only [shape_rank] using all s.rank

theorem legal_run (s : Shape) :
    Meaning (limits 16 2) (List.replicate 8 65) (prefixRun s)
      (List.replicate (2*(prefixRun s).length) 65) := by
  let tokens (s : Shape) := (prefixRun s).flatMap Phrase.tokens
  have check : ∀ i : Fin 24,
      phrases (tokens (shape i)) = prefixRun (shape i) ∧
      LZ.decode (limits 16 2) (List.replicate 8 65) (tokens (shape i)) =
        some (List.replicate (2*(prefixRun (shape i)).length) 65) := by decide +kernel
  have h := check s.rank
  rw [shape_rank] at h
  have run := converted (LZ.decode_iff.mp h.2)
  rwa [h.1] at run

theorem saturation (s : Shape) (full : s.slots.length = 8) : s.level = 8 := by
  have values : ∀ k : Fin 24, (shape k).slots.length = 8 → (shape k).level = 8 := by decide +kernel
  have check := values s.rank
  rw [shape_rank] at check;exact check full

theorem shortest (r : Recent) (ps : List Phrase) (full : ((initial r).scan ps).allowed.slots.length = 8) :
    8 ≤ ps.length := by
  have high := saturation _ full
  have low := lower_level (initial r) ps
  rw [high,show (initial r).allowed.level = 0 by rfl] at low
  simpa using low

theorem sharp_length : path.length = 8 ∧ ((initial {}).scan path).allowed.slots.length = 8 :=
  by decide +kernel

end RCompress.Brotli.Encode.Cache
