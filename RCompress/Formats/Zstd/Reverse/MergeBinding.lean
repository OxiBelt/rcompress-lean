import RCompress.Formats.Zstd.Reverse.MergeCopies
import RCompress.Formats.Zstd.Reverse.AnchorAdjacency
import RCompress.Formats.Zstd.Joint.DeferredLiterals

namespace RCompress.Zstd.Backward.Fuse
open LZ Anchor

variable {ts us : List Token}

theorem insert_normal (t : Token) (ok : normal ts) : normal (add t ts) := by
  cases t with
  | lit => exact ok
  | copy d x =>
    cases ts with
    | nil => simp [normal,apart,add]
    | cons a ts =>
      cases a with
      | lit b => simpa [normal,apart,add] using ok
      | copy e y =>
        by_cases same : d = e
        · subst e;simpa [normal,apart,add] using ok
        · simpa [normal,apart,add,same] using ok

theorem done (ts : List Token) : normal (fold ts) := by
  induction ts with
  | nil => rfl
  | cons t _ ih => exact insert_normal t ih

theorem stable (ok : normal ts) : fold ts = ts := by
  induction ts with
  | nil => rfl
  | cons t ts ih =>
    have tail : normal ts := by
      cases t with
      | lit => exact ok
      | copy d x =>
        cases ts with
        | nil => rfl
        | cons a ts => cases a <;> simp [normal,apart] at * <;> grind
    change add t (fold ts) = _
    rw [ih tail]
    cases t with
    | lit => rfl
    | copy d x =>
      cases ts with
      | nil => rfl
      | cons a ts =>
        cases a with
        | lit => rfl
        | copy e y =>
          simp only [normal,apart,Bool.and_eq_true,decide_eq_true_eq] at ok
          rw [add,ite_eq_right (fun h => ok.2.1 (congrArg some h))]

theorem fixed : fold ts = ts ↔ normal ts := by
  constructor
  · intro eq
    have h := done ts
    rwa [eq] at h
  · exact stable

theorem idempotent (ts : List Token) : fold (fold ts) = fold ts := stable (done ts)

theorem Coalesces.pool (ok : Coalesces ts us) : Group.pool us = Group.pool ts := by
  induction ok with
  | nil => rfl
  | push t _ ih =>
    cases t with
    | lit b => exact congrArg (b::·) ih
    | copy => exact ih
  | join _ ih => exact ih

theorem Coalesces.balance (ok : Coalesces ts us) :
    us.length + Joined.count ts = ts.length + Joined.count us := by
  induction ok with
  | nil => rfl
  | push t _ ih => cases t <;> simp only [List.length_cons,Joined.count] <;> omega
  | join _ ih => simp only [List.length_cons,Joined.count] at *;omega

theorem Coalesces.order (ok : Coalesces ts us) :
    us = ts ∨ us.length < ts.length := by
  induction ok with
  | nil => exact .inl rfl
  | push t _ ih =>
    rcases ih with eq|le
    · exact .inl (congrArg (t::·) eq)
    · exact .inr (Nat.succ_lt_succ le)
  | join _ ih =>
    right
    rcases ih with eq|le
    · rw [← eq];simp
    · simp only [List.length_cons] at *;omega

theorem strict (bad : ¬normal ts) : Joined.count (fold ts) < Joined.count ts := by
  have short := (related ts).order.resolve_left (fun eq => bad (fixed.mp eq))
  have eq := (related ts).balance
  omega

end RCompress.Zstd.Backward.Fuse
