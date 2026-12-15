import RCompress.Formats.Gzip.GTurnModel

namespace RCompress.Wire.Observation.Phase
variable {a stop w : Nat} {xs : List Nat}

/-- Credit is the part of the last interval used through position a.
    The remaining slack is the interval suffix strictly after a. -/
theorem envelope (pos : 0 < w) (order : (a::xs).Pairwise (· ≤ ·))
    (within : a < stop) (length : stop ≤ a+w) :
    w*(pull w stop xs).length ≤ gaps w a xs + (a+w-stop) ∧
    gaps w a xs ≤ (2*w-1)*(pull w stop xs).length + (stop-a-1) := by
  induction xs generalizing a stop with
  | nil => simp [pull,gaps]
  | cons b bs ih =>
    obtain ⟨leader,rest⟩ := List.pairwise_cons.mp order
    have le := leader _ (List.mem_cons_self ..)
    rw [pull,gaps]
    split
    next later =>
      obtain ⟨lower,upper⟩ := ih rest (show b < b+w by omega) (Nat.le_refl _)
      rw [List.length_cons,Nat.mul_succ,Nat.mul_succ]
      omega
    next early =>
      have := ih rest (show b < stop by omega) (by omega)
      omega

theorem ratio (pos : 0 < w) (order : xs.Pairwise (· ≤ ·)) :
    let k := (pull w 0 xs).length
    let s := total w (fun p => (misses (lineAt w p) xs).length)
    w*k ≤ s ∧ s ≤ (2*w-1)*k := by
  dsimp only
  cases xs with
  | nil =>
    change w*0 ≤ total w (fun _ => 0) ∧ total w (fun _ => 0) ≤ (2*w-1)*0
    rw [constant];omega
  | cons a xs =>
    rw [average pos order,pull,ite_eq_left (Nat.zero_le _),List.length_cons,Nat.mul_succ,
      Nat.mul_succ]
    have := envelope pos order (show a < a+w by omega) (Nat.le_refl _)
    omega

end RCompress.Wire.Observation.Phase

namespace RCompress.Wire.Observation.Phase
variable {i j p w : Nat} {ps sites : List Nat}

theorem inside (pos : 0 < w) (i p : Nat) :
    let b := lineAt w p i * w - p
    b ≤ i ∧ i < b+w := by
  have low := Nat.div_mul_le_self (p+i) w
  have high := (Nat.div_lt_iff_lt_mul pos).mp (Nat.lt_succ_self ((p+i)/w))
  rw [Nat.succ_mul] at high
  unfold lineAt
  dsimp only
  omega

theorem shift (pos : 0 < w) (p : Nat)
    (cover : sites.map (lineAt w p) ⊆ reads 1 ps) :
    sites ⊆ reads w (ps.map (fun x => x*w-p)) := by
  intro i hit
  obtain ⟨j,mem,low,high⟩ := read_iff.mp (cover (List.mem_map.mpr ⟨i,hit,rfl⟩))
  have eq : j = lineAt w p i := by omega
  subst j
  exact read_iff.mpr ⟨_,List.mem_map.mpr ⟨_,mem,rfl⟩,inside pos i p⟩

theorem both_lines (pos : 0 < w) (p : Nat) (cover : sites ⊆ reads w ps) :
    sites.map (lineAt w p) ⊆ reads 1 (ps.flatMap fun j => [lineAt w p j,lineAt w p j+1]) := by
  intro l hit
  obtain ⟨i,mem,rfl⟩ := List.mem_map.mp hit
  obtain ⟨j,ok,lo,hi⟩ := read_iff.mp (cover mem)
  have low := rises w p _ _ lo
  have high := rises w p _ _ (Nat.le_of_lt hi)
  have next : lineAt w p (j+w) = lineAt w p j+1 := by
    rw [lineAt,lineAt,← Nat.add_assoc,Nat.add_div_right _ pos]
  refine read_iff.mpr ⟨lineAt w p i,List.mem_flatMap.mpr ⟨j,ok,?_⟩,Nat.le_refl _,Nat.lt_succ_self _⟩
  simp;omega

theorem extremes (pos : 0 < w) (p : Nat) (order : sites.Pairwise (· ≤ ·)) :
    (pull w 0 sites).length ≤ (misses (lineAt w p) sites).length ∧
    (misses (lineAt w p) sites).length ≤ 2*(pull w 0 sites).length := by
  have sorted : (sites.map (lineAt w p)).Pairwise (· ≤ ·) :=
    List.pairwise_map.mpr (order.imp (by apply rises))
  obtain ⟨a,b⟩ := optimal pos order
  obtain ⟨c,d⟩ := optimal (by decide : 0 < 1) sorted
  unfold misses
  refine ⟨by simpa using b _ (shift pos p c),?_⟩
  apply Nat.le_trans (d _ (both_lines pos p a))
  generalize pull w 0 sites = starts
  induction starts with
  | nil => exact Nat.zero_le _
  | cons x xs ih =>
    rw [List.flatMap_cons,List.length_append,List.length_cons]
    simp only [List.length_cons,List.length_nil]
    omega

end RCompress.Wire.Observation.Phase

namespace RCompress.Gzip.Subfields.Examples
open Wire.Observation Phase

/-- The last required byte is exactly w−1. -/
def span (w : Nat) := exampleOf 1 (w-8)

variable {w : Nat}

theorem legal_span (lo : 8 ≤ w) (hi : w < 65536) : valid (span w) ∧
    (bytes (span w)).length = w := by
  obtain ⟨ok,n,sum⟩ := realizes (more := 1) (data := w-8) (by omega)
  refine ⟨ok,?_⟩
  unfold span;rw [account,n,sum];omega

theorem endpoints (lo : 8 ≤ w) :
    0 ∈ marks (span w) ∧ w-1 ∈ marks (span w) := by
  have eq : w-1 = (padding (w-8)).bytes.length+3 := by rw [size];simp [padding];omega
  unfold span exampleOf
  rw [marks]
  refine ⟨List.mem_append_left _ (List.mem_range.mpr (by decide)),?_⟩
  exact List.mem_append_right _ (List.mem_map.mpr
    ⟨3,by rw [List.replicate_one,marks];simp,eq.symm⟩)

theorem free (lo : 8 ≤ w) (hi : w < 65536) :
    (pull w 0 (marks (span w))).length = 1 := by
  obtain ⟨cover,best⟩ := optimal (by omega : 0 < w) (order (span w))
  have upper : (pull w 0 (marks (span w))).length ≤ [0].length := by
    apply best
    intro i mem
    have := marked mem
    rw [(legal_span lo hi).2] at this
    exact Wire.Observation.read_iff.mpr ⟨0,by simp,Nat.zero_le _,by omega⟩
  obtain ⟨_,hit,_⟩ := Wire.Observation.read_iff.mp (cover (endpoints lo).1)
  have := List.length_pos_of_mem hit
  rw [List.length_singleton] at upper
  omega

theorem mean (lo : 8 ≤ w) (hi : w < 65536) :
    total w (fun p => (misses (lineAt w p) (marks (span w))).length) =
      (2*w-1)*(pull w 0 (marks (span w))).length := by
  rw [free lo hi,formula (by omega)]
  simp [span,exampleOf,sumPrice,afterPrice,padding]
  omega

theorem phase_one (lo : 8 ≤ w) (hi : w < 65536) :
    (misses (lineAt w 1) (marks (span w))).length = 2 := by
  have pos : 0 < w := by omega
  have top := (extremes pos 1 (order (span w))).2
  rw [free lo hi] at top
  have sorted : ((marks (span w)).map (lineAt w 1)).Pairwise (· ≤ ·) :=
    List.pairwise_map.mpr ((order _).imp (by apply rises))
  have cover := (optimal (by decide : 0 < 1) sorted).1
  obtain ⟨left,right⟩ := endpoints lo
  have one : lineAt w 1 0 = 0 := Nat.div_eq_of_lt (by omega)
  have two : lineAt w 1 (w-1) = 1 := by
    rw [lineAt,show 1+(w-1) = w by omega,Nat.div_self pos]
  have force : [0,1] ⊆ reads 1 (misses (lineAt w 1) (marks (span w))) := by
    intro i mem
    apply cover
    rcases List.mem_cons.mp mem with rfl|hit
    · exact List.mem_map.mpr ⟨_,left,one⟩
    · rw [List.mem_singleton.mp hit];exact List.mem_map.mpr ⟨_,right,two⟩
  have small := lower (by decide : [0,1].Pairwise (fun i j => i+1 ≤ j)) force
  simp only [List.length_cons,List.length_nil] at small
  omega

end RCompress.Gzip.Subfields.Examples
