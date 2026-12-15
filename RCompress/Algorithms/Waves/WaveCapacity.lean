import RCompress.Algorithms.Waves.WaveProfiles

namespace RCompress.LZ.Wave.Profile

def finalIssue (r n : Nat) : List Task :=
  if n = 0 then [] else [⟨⟨2^r,roundsFor n 1⟩,n⟩]

def blocks (r n : Nat) :=
  let w := 2^r
  List.replicate (n/w) (Task.mk ⟨w,r⟩ w) ++ finalIssue r (n%w)

def budget (r n : Nat) :=
  (n/2^r)*r + roundsFor (n%2^r) 1

theorem divide {w : Nat} (pos : 0 < w) (n : Nat) :
    rounds w n = n/w + (if n%w = 0 then 0 else 1) := by
  have arith := Nat.div_add_mod n w
  rw [Nat.mul_comm w] at arith
  have size := Nat.mod_lt n pos
  apply Nat.le_antisymm
  · rw [rounds_le pos,Nat.add_mul]
    split <;> simp only [Nat.zero_mul,Nat.one_mul] <;> omega
  · have need := LZ.capacity pos n
    by_cases h : n/w < rounds w n
    · split <;> omega
    have upper := Nat.mul_le_mul_right w (Nat.le_of_not_gt h)
    have eq : rounds w n = n/w := by
      by_cases bad : rounds w n < n/w
      · have := Nat.mul_le_mul_right w (show rounds w n+1 ≤ n/w from bad)
        rw [Nat.succ_mul] at this
        omega
      · omega
    rw [ite_eq_left (show n%w = 0 by omega)];omega

theorem price (r n : Nat) : total.score (blocks r n) = (rounds (2^r) n,budget r n) := by
  rw [score,divide (Nat.pow_pos (by decide)),blocks,budget]
  simp only [List.length_append,List.map_append,List.length_replicate,List.map_replicate,
    List.sum_append,List.sum_replicate_nat]
  rw [finalIssue]
  split
  next eq =>
    rw [eq,show roundsFor 0 1 = 0 from rfl]
    rfl
  next => rfl

variable {h out : Bytes} {xs : List Op}

theorem tailPlan (r : Nat) (ok : execute h xs = some out) (small : xs.length ≤ 2^r) :
    Schedule (menu r) xs (finalIssue r xs.length) := by
  rw [finalIssue]
  split
  next zero =>
    rw [List.eq_nil_of_length_eq_zero zero];exact .nil
  next ne =>
    have fit : roundsFor xs.length 1 ≤ r :=
      (stages (Nat.le_refl 1) _ _).mpr (by simpa)
    have depth := (stages (Nat.le_refl 1) xs.length (roundsFor xs.length 1)).mp (Nat.le_refl _)
    rw [Nat.mul_one] at depth
    have allow : Allows ⟨2^r,roundsFor xs.length 1⟩ xs :=
      ⟨by omega,small,(finished ok _).mp (full ok depth)⟩
    have endAt := Schedule.issue (options.mpr ⟨rfl,fit⟩) allow .nil
    rwa [List.append_nil] at endAt

theorem layout (r : Nat) (ok : execute h xs = some out) :
    Schedule (menu r) xs (blocks r xs.length) := by
  let w := 2^r
  let q := xs.length/w
  have pos : 0 < w := Nat.pow_pos (by decide)
  have div : q*w+xs.length%w = xs.length :=
    by rw [Nat.mul_comm];exact Nat.div_add_mod ..
  obtain ⟨_,_,head,rest,_⟩ := tail ok (q*w)
  have first : Plan w (xs.take (q*w)).length (List.replicate q w) := by
    rw [Plan,List.length_take,List.sum_replicate_nat]
    exact ⟨by omega,fun a h => by rw [List.eq_of_mem_replicate h];exact ⟨pos,Nat.le_refl _⟩⟩
  have prefixPlan := planOf (options (m := ⟨w,r⟩) (r := r) |>.mpr
    ⟨rfl,Nat.le_refl _⟩) (Nat.le_refl _) head first
  rw [List.map_replicate] at prefixPlan
  have same : (xs.drop (q*w)).length = xs.length%w := by rw [List.length_drop];omega
  have last := tailPlan r rest (by rw [same];exact Nat.le_of_lt (Nat.mod_lt _ pos))
  rw [same] at last
  have both := prefixPlan.join last
  rw [List.take_append_drop] at both
  exact both

end RCompress.LZ.Wave.Profile

namespace RCompress.LZ.Wave.Profile

variable {h out : Bytes} {xs : List Op} {r : Nat} {x : Price}

theorem cap (ok : execute h xs = some out) (mem : x ∈ profile total r xs) :
    x.2 ≤ budget r xs.length := by
  obtain ⟨_,efficient⟩ := (total.optimal.mp mem)
  have lo := (range (peak := false) mem).1
  by_cases cheaper : x.2 ≤ budget r xs.length
  · exact cheaper
  · have eq := efficient _ ⟨_,layout r ok,price ..⟩ ⟨lo,Nat.le_of_not_ge cheaper⟩
    have h := congrArg Prod.snd eq
    simp only at h;omega

theorem room (ok : execute h xs = some out) (r : Nat) :
    (profile total r xs).length ≤ budget r xs.length + 1 :=
  count (peak := false) (fun _ hit => cap ok hit)

end RCompress.LZ.Wave.Profile
