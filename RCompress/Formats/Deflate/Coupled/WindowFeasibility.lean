import RCompress.Formats.Deflate.Coupled.NibbleStore

namespace RCompress.Deflate.Coupled.Nibble
open RCompress.Deflate.Dynamic LZ Wire PrefixCode

/-- The interval may be empty. Both endpoints remain valid window
    indices even if no single origin can carry all input bytes. -/
structure Range where
  lo : Window := 0
  hi : Window := 241
  deriving Repr, DecidableEq

def Range.meet (p q : Range) : Range :=
  ⟨⟨max p.lo.val q.lo.val,by omega⟩,⟨min p.hi.val q.hi.val,by omega⟩⟩

def restrict (x : UInt8) : Range :=
  ⟨⟨x.toNat-14,by have := x.toNat_lt;omega⟩,⟨min 241 x.toNat,by omega⟩⟩

def Range.admits (p : Range) (a : Window) := p.lo.val ≤ a.val ∧ a.val ≤ p.hi.val
instance (p : Range) (a : Window) : Decidable (p.admits a) := by
  unfold Range.admits;infer_instance

def narrow (p : Range) (x : UInt8) := p.meet (restrict x)
def bounds (xs : Bytes) := xs.foldl narrow ({} : Range)

theorem Range.admits_meet (p q : Range) (a : Window) :
    (p.meet q).admits a ↔ p.admits a ∧ q.admits a := by
  simp only [Range.admits,Range.meet]
  omega

theorem allowed (x : UInt8) (a : Window) : (restrict x).admits a ↔ contains a x := by
  simp only [Range.admits,restrict,contains]
  omega

theorem fold (p : Range) (xs : Bytes) (a : Window) :
    (xs.foldl narrow p).admits a ↔ p.admits a ∧ Within a xs := by
  induction xs generalizing p with
  | nil => simp [Within]
  | cons x xs ih =>
    rw [List.foldl_cons,ih,narrow,Range.admits_meet,allowed]
    simp [Within,and_assoc]

theorem feasible (xs : Bytes) (a : Window) : (bounds xs).admits a ↔ Within a xs := by
  rw [bounds,fold]
  have h : ({} : Range).admits a := by simp [Range.admits];omega
  exact and_iff_right h

theorem exists_window (xs : Bytes) :
    (∃ a, Within a xs) ↔ (bounds xs).lo.val ≤ (bounds xs).hi.val := by
  constructor
  · rintro ⟨a,h⟩
    exact Nat.le_trans ((feasible xs a).mpr h).1 ((feasible xs a).mpr h).2
  · intro ok
    exact ⟨_,(feasible xs (bounds xs).lo).mp ⟨Nat.le_refl _,ok⟩⟩

theorem batch (xs ys : Bytes) (a : Window) :
    ((bounds xs).meet (bounds ys)).admits a ↔ (bounds (xs++ys)).admits a := by
  rw [Range.admits_meet,feasible,feasible,feasible,Within,Within,Within,List.forall_mem_append]

theorem short_range {x : UInt8} {xs : Bytes} (p : Range) :
    let b := (x::xs).foldl narrow p
    b.hi.val ≤ b.lo.val+14 := by
  have mono (ps : Range) :
      ps.lo.val ≤ (xs.foldl narrow ps).lo.val ∧ (xs.foldl narrow ps).hi.val ≤ ps.hi.val := by
    induction xs generalizing ps with
    | nil => simp
    | cons y ys ih =>
      have h := ih (narrow ps y)
      rw [List.foldl_cons]
      simp only [narrow,Range.meet] at h ⊢
      omega
  have h := mono (narrow p x)
  simp only [List.foldl_cons,narrow,Range.meet,restrict] at h ⊢
  omega

end RCompress.Deflate.Coupled.Nibble
