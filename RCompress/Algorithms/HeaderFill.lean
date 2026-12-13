import RCompress.Spec.HeaderArea
import RCompress.Prefix.Histogram

namespace RCompress.Deflate.Describe.Refit
open PrefixCode Joint

/-- Fill a sparse singleton or empty tree using mandatory fields.
    Never change the width of an active symbol. -/
def fill : List Nat → List Nat
  | _::_::tail =>
    if tail.count 1 = 0 then 1::1::tail else 1::0::tail
  | ds => ds

def close (ds : List Nat) := if area ds = 128 then ds else fill ds

variable {ds ws : List Nat} {n : Nat}

theorem single_space (bound : ∀ d ∈ ds, d ≤ 1) : area ds = 64*ds.count 1 := by
  induction ds with
  | nil => rfl
  | cons d ds ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp bound
    rw [area_cons,ih tail,List.count_cons]
    rcases (show d = 0 ∨ d = 1 by omega) with rfl | rfl
    · simp [slot]
    · simp [slot];omega

theorem filled (size : 4 ≤ ds.length) (bound : ∀ d ∈ ds, d ≤ 1) (sparse : ds.count 1 ≤ 1) :
    (fill ds).length = ds.length ∧ Small (fill ds) ∧ area (fill ds) = 128 ∧
    ∀ i, 0 < width ds i → width (fill ds) i = width ds i := by
  obtain _ | ⟨a,_|⟨b,tail⟩⟩ := ds <;> try contradiction
  obtain ⟨ha,others⟩ := List.forall_mem_cons.mp bound
  obtain ⟨hb,rest⟩ := List.forall_mem_cons.mp others
  have short : Small tail := fun d mem => Nat.lt_of_le_of_lt (rest d mem) (by decide)
  have areaTail := single_space rest
  have first : a = 0 ∨ a = 1 := by omega
  have second : b = 0 ∨ b = 1 := by omega
  rw [fill]
  split
  next zeroes =>
    refine ⟨rfl,List.forall_mem_cons.mpr ⟨by decide,List.forall_mem_cons.mpr ⟨by decide,short⟩⟩,?_,?_⟩
    · rw [area_cons,area_cons,areaTail,zeroes];rfl
    · intro i
      cases i with
      | zero => simp [width];omega
      | succ i => cases i <;> simp [width];omega
  next nonempty =>
    rw [List.count_cons,List.count_cons] at sparse
    have both : a = 0 ∧ b = 0 ∧ tail.count 1 = 1 := by
      rcases first with rfl | rfl <;> rcases second with rfl | rfl <;> simp at sparse <;> omega
    refine ⟨rfl,List.forall_mem_cons.mpr ⟨by decide,List.forall_mem_cons.mpr ⟨by decide,short⟩⟩,?_,?_⟩
    · rw [area_cons,area_cons,areaTail,both.2.2];rfl
    · intro i;cases i <;> simp [width,both.1,both.2.1]

theorem close_ok (ok : PM.Sparse ws ds 7) (lo : 4 ≤ ds.length) (hi : ds.length ≤ 19) :
    Shape (close ds) ∧ (close ds).length = ds.length ∧
      ∀ i, 0 < width ds i → width (close ds) i = width ds i := by
  have small : Small ds := fun d m => Nat.lt_succ_of_le (ok.fits.2 _ m)
  rw [close]
  split
  next complete => exact ⟨⟨lo,hi,small,complete⟩,rfl,fun _ _ => rfl⟩
  next room =>
    have invalid : used ds 7 ≠ 2^7 := by rw [occupancy small];exact room
    obtain ⟨cap,cnt⟩ := ok.shape.resolve_left invalid
    have limit : ∀ d ∈ ds, d ≤ 1 := fun d m => of_decide_eq_true (List.all_eq_true.mp cap _ m)
    obtain ⟨size,bound,eq,hit⟩ := filled lo limit cnt
    exact ⟨⟨by rwa [size],by rwa [size],bound,eq⟩,size,hit⟩

end RCompress.Deflate.Describe.Refit
