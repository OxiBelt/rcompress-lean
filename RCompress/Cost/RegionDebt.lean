import RCompress.Cost.DelaySlots

namespace RCompress.Brotli.Encode.Optimal
open Cache

def debt (a : Shape) :=
  if a.newest.val > 0 then 2 else if a.prior.val > 0 then 1 else 0

def credit (base : Recent) : Phrase → Nat
  | .back _ d _ => if d = base.last then 3 else 0
  | .tail _ => 1

def allowance (v : Live) : List Phrase → Nat
  | [] => 0
  | q::ps => credit v.base q + allowance (fast v q) ps

def unresolved (s : Cursor) := s.pending.frames.length + debt s.pending.now.allowed

theorem obligation (s : Shape) (same : Bool) :
    let next := s.tick same
    if next == Cache.empty then debt next = 0
    else 1+debt next ≤ debt s+(if same then 3 else 0) := by
  have all : ∀ j : Fin 24, ∀ b : Bool,
      let next := (shape j).tick b
      if next == Cache.empty then debt next = 0
      else 1+debt next ≤ debt (shape j)+(if b then 3 else 0) := by decide +kernel
  simpa only [shape_rank] using all s.rank same

theorem reserve (m : Config) (p : Rates) (s : Cursor) (q : Phrase) :
    unresolved (feed m p s q) ≤ unresolved s + credit s.pending.now.base q := by
  rw [unresolved,act,count,unresolved,fast_eq]
  cases q with
  | tail =>
    by_cases eq : s.pending.now.allowed == Cache.empty <;>
      simp only [Live.next,credit,eq,Bool.false_eq_true,↓reduceIte] <;> omega
  | back xs d n =>
    have h := obligation s.pending.now.allowed (decide (d = s.pending.now.base.last))
    simp only [Live.next,credit,decide_eq_true_eq] at h ⊢
    by_cases eq : s.pending.now.allowed.tick (decide (d = s.pending.now.base.last)) == Cache.empty <;>
      simp only [eq,Bool.false_eq_true,↓reduceIte] at h ⊢ <;> omega

theorem bound (m : Config) (p : Rates) (s : Cursor) (ps : List Phrase) :
    unresolved (ps.foldl (feed m p) s) ≤ unresolved s + allowance s.pending.now ps := by
  induction ps generalizing s with
  | nil => exact Nat.le_refl _
  | cons a ps ih =>
    have tail := ih (feed m p s a)
    rw [act] at tail
    rw [List.foldl_cons,allowance]
    have := reserve m p s a
    omega

theorem outstanding (m : Config) (p : Rates) (r : Recent) (ps : List Phrase) :
    (ps.foldl (feed m p) (Cursor.start r)).pending.frames.length ≤ allowance (Cache.initial r) ps := by
  have low := bound m p (Cursor.start r) ps
  rw [show unresolved (Cursor.start r) = 0 by rfl,Nat.zero_add,unresolved] at low
  exact Nat.le_trans (Nat.le_add_right ..) low

end RCompress.Brotli.Encode.Optimal
