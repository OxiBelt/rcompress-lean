import RCompress.Formats.Deflate.SparsePrices

namespace RCompress.Deflate.Describe.Pulse.JointKey.Bucket.Bill

def price := 2292
def reward := 18676

def credit (k a : Nat) := reward - k * Weighted.cost a

def grants (k : Nat) (ws : List Nat) := (ws.map (credit k)).sum

def activeFee (n : Nat) := if n = 0 then 0 else reward

theorem place (k a n : Nat) :
    activeFee n ≤ k * (n * Weighted.cost a) + credit k a := by
  by_cases zero : n = 0
  · simp [activeFee,zero]
  · have cap := Nat.mul_le_mul_left k
      (Nat.le_mul_of_pos_left (Weighted.cost a) (show 0 < n by omega))
    rw [activeFee,ite_eq_right zero,credit]
    omega

theorem allowed (k : Nat) {ws xs : List Nat} {n : Nat} (fits : Weighted.Fits ws n xs) :
    reward * Weighted.active xs ≤ k*n + grants k ws := by
  induction ws generalizing xs n with
  | nil =>
    cases xs with
    | nil => simp [Weighted.active]
    | cons => contradiction
  | cons w ws ih =>
    cases xs with
    | nil => contradiction
    | cons a xs =>
      obtain ⟨le,rest⟩ := fits
      have held := ih rest
      have piece := place k w a
      have split : reward * Weighted.active (a::xs) = reward * Weighted.active xs + activeFee a := by
        by_cases zero : a = 0 <;> simp [zero,Weighted.active,activeFee,Nat.mul_succ]
      have count : grants k (w::ws) = credit k w + grants k ws := rfl
      have parts := congrArg (k * ·) (Nat.sub_add_cancel le)
      rw [Nat.mul_add] at parts
      rw [split,count]
      omega

def slots (w : Nat) := 2^(15-w)

def bill (x : Bank) (w : Nat) :=
  (price + slots w) * x.mass + grants (price + slots w) (Bank.prices false)

def loss (x : Bank) (w : Nat) :=
  bill x w - reward * Weighted.active x.coords

theorem paid {x : Bank} (ok : x.OK) (w : Nat) :
    reward * Weighted.active x.coords + loss x w = bill x w := by
  have dom : Bank.Domain false x.mass x := ⟨ok,by simp [Bank.charge]⟩
  exact Nat.add_sub_of_le (allowed _ (Bank.forward dom))

end RCompress.Deflate.Describe.Pulse.JointKey.Bucket.Bill

namespace RCompress.Deflate.Describe.Pulse.JointKey.Bucket.Bill

def zeroGrant := grants price (Zero.prices 17)

theorem near (p : Nat) :
    grants price (Zero.weights p) ≤ zeroGrant + price * (18*p) := by
  induction p with
  | zero => simp [zeroGrant,Zero.weights,Zero.prices]
  | succ p ih =>
    have eq : Zero.weights (p+1) = (p+1)::Zero.weights p := by
      rw [Zero.weights,Zero.at_next,List.cons_append,Zero.weights]
    rw [eq,grants,List.map_cons,List.sum_cons,credit]
    unfold grants at ih
    unfold reward price at *
    omega

theorem zero (xs : List Nat) :
    reward * Weighted.active (Zero.coords xs) ≤ price * xs.sum + zeroGrant := by
  obtain ⟨small,ok⟩ := Zero.valid xs
  have bound := allowed price ok
  have split := congrArg (price * ·) (Nat.sub_add_cancel small)
  rw [Nat.mul_add] at split
  have := near (Zero.tall xs).length
  omega

def funding (ws : List Nat) :=
  (ws.map (fun w => grants (price + slots w) (Bank.prices false))).sum

def chargeSlots (bs : List Batch) (ws : List Nat) :=
  (ws.map fun w => slots w * (stats bs w).mass).sum

def residual (bs : List Batch) (ws : List Nat) :=
  (ws.map fun w => loss (stats bs w) w).sum

theorem active_append (a b : List Nat) :
    Weighted.active (a++b) = Weighted.active a + Weighted.active b := by
  simp [Weighted.active,List.filter_append]

theorem account (bs : List Batch) (ws : List Nat) :
    reward * Weighted.active (coords bs ws) + residual bs ws =
      price * charge bs ws + chargeSlots bs ws + funding ws := by
  induction ws with
  | nil => simp [coords,Weighted.active,residual,charge,chargeSlots,funding]
  | cons w ws ih =>
    have pay := paid (x := stats bs w) (Bank.built _).1 w
    rw [bill,Nat.add_mul] at pay
    simp only [coords,List.flatMap_cons,residual,charge,chargeSlots,funding,List.map_cons,
      List.sum_cons,active_append,Nat.mul_add] at ih ⊢
    omega

theorem constants : price*318 + zeroGrant + funding values = 1263342 := by
  decide +kernel

end RCompress.Deflate.Describe.Pulse.JointKey.Bucket.Bill

namespace RCompress.Deflate.Describe.Pulse.JointKey.Bucket.Bill
open PrefixCode

theorem units (bs : List Batch) (w : Nat) :
    (stats bs w).mass = (bs.flatMap Batch.expand).count w := by
  induction bs with
  | nil => simp [stats,collect,Joint.group,Bank.mass]
  | cons b bs ih =>
    simp only [per_value,List.flatMap_cons,List.count_append,Batch.expand,List.count_replicate,
      beq_iff_eq,ih,Nat.add_comm]

theorem frequency (xs : List Nat) (w : Nat) :
    (stats (batches xs) w).mass = xs.count w := by rw [units,decode_batches]

theorem kraft (xs : List Nat) (n : Nat) (le : n ≤ 15) :
    chargeSlots (batches xs) ((List.range n).map (·+1)) = used xs n * 2^(15-n) := by
  induction n with
  | zero => simp [chargeSlots,used]
  | succ n ih =>
    have part := ih (by omega)
    unfold chargeSlots at part ⊢
    rw [List.range_succ,List.map_append,List.map_append,List.sum_append,part,
      List.map_singleton,List.map_singleton,List.sum_singleton,frequency,slots,used,
      show 15-n = 15-(n+1)+1 by omega,Nat.pow_succ,Nat.add_mul]
    simp only [Nat.mul_assoc,Nat.mul_comm,Nat.mul_left_comm]

theorem total (xs : List Nat) :
    chargeSlots (batches xs) values = used xs 15 := by
  rw [values,kraft xs 15 (by decide)];simp

theorem together (ls ds : List Nat) (k : Nat) :
    used (ls ++ ds) k = used ls k + used ds k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    simp only [used,ih,List.count_append]
    omega

end RCompress.Deflate.Describe.Pulse.JointKey.Bucket.Bill

namespace RCompress.Deflate.Describe.Pulse.JointKey.Bucket.Bill
open PrefixCode

theorem envelope {xs : List Nat} (cap : xs.length ≤ 318) :
    reward * Weighted.active (vector (batches xs)) + residual (batches xs) values ≤
      1263342 + used xs 15 := by
  have room : (Zero.lengths (batches xs)).sum + charge (batches xs) values ≤ 318 := by
    have h := capacity xs cap
    rw [stats,(Bank.built _).2.1] at h
    exact h
  have budget := Nat.mul_le_mul_left price room
  rw [Nat.mul_add] at budget
  have positive := account (batches xs) values
  rw [total] at positive
  have grant := zero (Zero.lengths (batches xs))
  rw [vector,active_append,Nat.mul_add]
  have := constants
  omega

theorem before {b : Dynamic.Books} (ok : Dynamic.CountsOK b) :
    reward * Weighted.active (vector (batches (Joint.input b))) +
      residual (batches (Joint.input b)) values ≤ 1328878 := by
  have bound := envelope (Joint.total_widths ok)
  rw [Joint.input,together] at bound
  have a : used b.literals 15 ≤ 32768 := b.left.1
  have d : used b.distances 15 ≤ 32768 := b.right.1
  unfold Joint.input
  omega

end RCompress.Deflate.Describe.Pulse.JointKey.Bucket.Bill

namespace RCompress.Deflate.Describe.Pulse.JointKey.Bucket.Bill
open PrefixCode RCompress.Deflate.Dynamic

theorem bound {b : Books} (size : CountsOK b) :
    Weighted.active (vector (batches (Joint.input b))) ≤ 71 := by
  have h := before size
  unfold reward at h
  omega

theorem singleton {xs : List Nat} (short : xs.all (· ≤ 1) = true) (n : Nat) :
    used xs (n+1) = xs.count 1 * 2^n := by
  induction n with
  | zero => simp [used]
  | succ n ih =>
    have missing : xs.count (n+2) = 0 := List.count_eq_zero_of_not_mem (by
      intro mem
      have cap := of_decide_eq_true (List.all_eq_true.mp short _ mem)
      omega)
    rw [used,ih,missing,Nat.add_zero,Nat.pow_succ,Nat.mul_comm 2,Nat.mul_assoc]

theorem full_or_rare {xs : List Nat} (ok : Accepted .complete xs) :
    used xs 15 = 32768 ∨ used xs 15 ≤ 16384 := by
  rcases ok with wrong|full|⟨tiny,k⟩
  · contradiction
  · exact Or.inl full
  · exact Or.inr (Nat.le_trans (Nat.le_of_eq (singleton tiny 14)) (Nat.mul_le_mul_right _ k))

theorem tight {b : Books} (size : CountsOK b)
    (legal : Legal .complete b.literals b.distances)
    (many : 71 ≤ Weighted.active (vector (batches (Joint.input b)))) :
    used (Joint.input b) 15 = 65536 ∧ residual (batches (Joint.input b)) values ≤ 2882 := by
  have left := full_or_rare legal.2.1
  have right := full_or_rare legal.2.2
  have limit := envelope (Joint.total_widths size)
  have cost := before size
  have parts : used (Joint.input b) 15 = used b.literals 15 + used b.distances 15 :=
    together ..
  unfold reward at limit cost
  omega

end RCompress.Deflate.Describe.Pulse.JointKey.Bucket.Bill

namespace RCompress.Deflate.Describe.Pulse.JointKey.Bucket.Bill

/-- Score of a pair of integer multipliers for support maximization.
    The Kraft price is one slot. -/
def approximate (p t : Nat) :=
  let subsidy := fun (ws : List Nat) (k : Nat) => (ws.map (fun a => t - k*Weighted.cost a)).sum
  p*318 + 65536 + subsidy (Zero.prices 17) p +
    (values.map fun w => subsidy (Bank.prices false) (p+slots w)).sum

theorem chosen : approximate price reward = 1328878 ∧ 1328878/reward = 71 := by
  decide +kernel

end RCompress.Deflate.Describe.Pulse.JointKey.Bucket.Bill
