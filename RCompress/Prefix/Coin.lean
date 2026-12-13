import RCompress.Prefix.Packages

/-!
Binary coin selection with proportional prices. Positions in a list
have the same denomination. Each successive row is worth twice as
much. For a code bound B we will use B rows with an identical input
alphabet. The target is an integer multiple of the largest coin.
-/
namespace RCompress.PrefixCode.PM

def mass : List Nat → Nat
  | [] => 0
  | n::ns => n+2*mass ns

def cost (base : Prices) (ns : List Nat) := (ns.map (fee base)).sum

structure Take where
  now : Nat
  above : List Nat
  deriving Repr, DecidableEq

def Take.counts (r : Take) := r.now::r.above

def Take.bill (r : Take) (base front : Prices) := fee front r.now + cost base r.above

/-- A comparison may overfill the demand. -/
structure Eligible (base front : Prices) (top extra : Nat) (r : Take) : Prop where
  first : r.now ≤ front.length
  height : r.above.length = extra
  widths : ∀ k ∈ r.above, k ≤ base.length
  enough : top * 2^extra ≤ mass r.counts

def pull (m : Merge) (r : Take) : Take :=
  let i := m.left r.now
  ⟨2*i,(r.now-i)::r.above⟩

/-- Only mask bits and upper selection counts are needed on the
    return path. -/
def solve (base : Prices) (top : Nat) (front : Prices) : Nat → Take
  | 0 => ⟨top,[]⟩
  | n+1 =>
    let m := promote base front
    pull m (solve base top m.values n)

variable {base front : Prices} {top n i j : Nat} {r : Take} {rest : List Nat}

theorem send (a : Sorted base) (b : Sorted front)
    (valid : Eligible base front top (n+1) ⟨i,j::rest⟩) :
    let up : Take := ⟨i/2+j,rest⟩
    Eligible base (promote base front).values top n up ∧
      up.bill base (promote base front).values ≤ (Take.mk i (j::rest)).bill base front := by
  obtain ⟨first,height,all,enough⟩ := valid
  obtain ⟨second,later⟩ := List.forall_mem_cons.mp all
  obtain ⟨fit,le⟩ := forward a b first second
  simp only [Take.counts,mass,Nat.pow_succ,List.length_cons] at enough height
  rw [← Nat.mul_assoc] at enough
  refine ⟨⟨fit,Nat.succ.inj height,later,?_⟩,?_⟩
  · simp only [Take.counts,mass]
    omega
  · simp only [Take.bill,cost,List.map_cons,List.sum_cons] at *
    omega

theorem receive (valid : Eligible base (promote base front).values top n r)
    (exactMass : mass r.counts = top * 2^n) :
    let down := pull (promote base front) r
    Eligible base front top (n+1) down ∧
    mass down.counts = top * 2^(n+1) ∧
    down.bill base front = r.bill base (promote base front).values := by
  obtain ⟨le,left,right,split⟩ := backward base front valid.first
  have sizes : mass (pull (promote base front) r).counts = top * 2^(n+1) := by
    rw [Nat.pow_succ,← Nat.mul_assoc,← exactMass]
    simp only [pull,Take.counts,mass]
    omega
  refine ⟨⟨left,by simp [pull,valid.height],List.forall_mem_cons.mpr ⟨right,valid.widths⟩,
    Nat.le_of_eq sizes.symm⟩,sizes,?_⟩
  simp only [pull,Take.bill,cost,List.map_cons,List.sum_cons]
  omega

theorem optimal (a : Sorted base) (b : Sorted front)
    (valid : Eligible base front top n r) :
    let solution := solve base top front n
    Eligible base front top n solution ∧
    mass solution.counts = top * 2^n ∧ solution.bill base front ≤ r.bill base front := by
  induction n generalizing front r with
  | zero =>
    obtain ⟨first,height,_,enough⟩ := valid
    have eq := List.length_eq_zero_iff.mp height
    simp only [Take.counts,mass,eq,Nat.pow_zero,Nat.mul_one,Nat.mul_zero,Nat.add_zero] at enough
    refine ⟨⟨Nat.le_trans enough first,rfl,by simp [solve],?_⟩,?_,?_⟩
    · simp [solve,Take.counts,mass]
    · simp [solve,Take.counts,mass]
    · simp [solve,Take.bill,cost,eq,fee_mono front enough]
  | succ n ih =>
    obtain ⟨i,_|⟨j,rest⟩⟩ := r
    · have := valid.height;simp at this
    obtain ⟨up,better⟩ := send a b valid
    obtain ⟨eligible,exactMass,best⟩ := ih (promoted a b) up
    obtain ⟨feasible,precise,price⟩ := receive (front := front) eligible exactMass
    rw [solve]
    exact ⟨feasible,precise,Nat.le_trans (Nat.le_of_eq price) (Nat.le_trans best better)⟩

/-- Denominations run from 1 at the bottom to 2^(B-1) at the top. -/
def selection (weights : Prices) (bits : Nat) :=
  (solve weights (2*(weights.length-1)) weights (bits-1)).counts

/-- One number per denomination. Each count selects the cheapest
    available prefix at that level. -/
def Admitted (n bits : Nat) (counts : List Nat) :=
  counts.length = bits ∧ (∀ k ∈ counts, k ≤ n) ∧ (n-1)*2^bits ≤ mass counts

theorem full_mass (n bits : Nat) :
    mass (List.replicate bits n) + n = n * 2^bits := by
  induction bits with
  | zero => simp [mass]
  | succ b ih =>
    rw [List.replicate_succ,mass,Nat.pow_succ,← Nat.mul_assoc,← ih]
    omega

theorem all_levels {n bits : Nat} (room : n ≤ 2^bits) :
    Admitted n bits (List.replicate bits n) := by
  have := full_mass n bits
  refine ⟨by simp,fun k mem => Nat.le_of_eq (List.eq_of_mem_replicate mem),?_⟩
  rw [Nat.sub_mul,Nat.one_mul]
  omega

theorem admitted_iff {xs : Prices} {n : Nat} {p : Take} :
    Admitted xs.length (n+1) p.counts ↔ Eligible xs xs (2*(xs.length-1)) n p := by
  have eq : 2*(xs.length-1)*2^n = (xs.length-1)*2^(n+1) := by
    rw [Nat.pow_succ,Nat.mul_comm 2 (xs.length-1),Nat.mul_assoc,Nat.mul_comm 2]
  simp only [Admitted,Take.counts,List.length_cons,Nat.succ.injEq,List.forall_mem_cons]
  constructor
  · rintro ⟨height,⟨first,rest⟩,total⟩
    exact ⟨first,height,rest,by rw [eq];exact total⟩
  · intro h; exact ⟨h.height,⟨h.first,h.widths⟩,by rw [← eq];exact h.enough⟩

theorem selection_optimal {xs ns : List Nat} {bits : Nat} (sorted : Sorted xs)
    (depth : 0 < bits) (other : Admitted xs.length bits ns) :
    let r := selection xs bits
    Admitted xs.length bits r ∧ mass r = (xs.length-1)*2^bits ∧ cost xs r ≤ cost xs ns := by
  cases bits with
  | zero => contradiction
  | succ n =>
    cases ns with
    | nil => have := other.1;contradiction
    | cons i rest =>
      have valid := (admitted_iff (p := ⟨i,rest⟩)).mp other
      obtain ⟨ok,eq,le⟩ := optimal sorted sorted valid
      have top : 2*(xs.length-1)*2^n = (xs.length-1)*2^(n+1) := by
        rw [Nat.pow_succ,Nat.mul_comm 2 (xs.length-1),Nat.mul_assoc,Nat.mul_comm 2]
      exact ⟨admitted_iff.mpr ok,eq.trans top,le⟩

theorem feasible {xs : Prices} {bits : Nat} (sorted : Sorted xs)
    (depth : 0 < bits) (room : xs.length ≤ 2^bits) :
    Admitted xs.length bits (selection xs bits) ∧
      mass (selection xs bits) = (xs.length-1)*2^bits := by
  obtain ⟨ok,precise,_⟩ := selection_optimal sorted depth (all_levels room)
  exact ⟨ok,precise⟩

end RCompress.PrefixCode.PM
