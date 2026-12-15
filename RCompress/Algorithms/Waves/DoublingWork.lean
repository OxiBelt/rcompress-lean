import RCompress.Algorithms.Waves.WaveExecution

namespace RCompress.LZ.Wave

def active (c : Cell) := !ready c

/-- Substitute on the suffix using absolute lane indices into the
    complete old table. Keep the resolved prefix untouched. -/
def trim (cs : List Cell) (k : Nat) :=
  cs.take k ++ (cs.drop k).map (route cs.toArray)

def staged (cs : List Cell) : Nat → List Cell
  | 0 => cs
  | r+1 => trim (staged cs r) (2^r)

variable {cs : List Cell} {h v : Bytes} {xs : List Op} {i n r : Nat}

theorem trimmed {k : Nat} (frozen : ∀ z ∈ cs.take k, ready z) :
    trim cs k = jump cs := by
  have eq : (cs.take k).map (route cs.toArray) = cs.take k := by
    refine Eq.trans (List.map_congr_left (g := id) ?_) (List.map_id _)
    intro a mem
    have yes := frozen _ mem
    cases a <;> first | rfl | contradiction
  rw [trim,jump]
  have rest := congrArg (List.map (route cs.toArray)) (List.take_append_drop k cs)
  rw [List.map_append,eq] at rest
  exact rest

theorem frozen (ok : Describes h v cs) (r : Nat) :
    ∀ c ∈ (power cs r).take (2^r), ready c := by
  intro c mem
  obtain ⟨i,get⟩ := List.mem_iff_getElem?.mp mem
  rw [List.getElem?_take] at get
  split at get
  next small =>
    have bound := (List.getElem?_eq_some_iff.mp get).choose
    rw [power_length] at bound
    rw [terminal,← located get,logarithmic]
    have le := progress ok (a := .lane i) bound (2^r)
    rw [Cell.address] at le;omega
  next => contradiction

theorem equivalent (ok : Describes h v cs) (r : Nat) : staged cs r = power cs r := by
  induction r with
  | zero => rfl
  | succ r ih => rw [staged,ih,trimmed (frozen ok r),power]

end RCompress.LZ.Wave

namespace RCompress.LZ.Wave

def lookups (cs : List Cell) : Nat → Nat
  | 0 => 0
  | r+1 => lookups cs r + (power cs r).countP active

def updates (n : Nat) : Nat → Nat
  | 0 => 0
  | r+1 => updates n r + (n-2^r)

theorem suffixOnly {h v : Bytes} {cs : List Cell} (ok : Describes h v cs) (r : Nat) :
    (power cs r).countP active = ((power cs r).drop (2^r)).countP active := by
  have none : ((power cs r).take (2^r)).countP active = 0 := by
    apply List.countP_eq_zero.mpr
    intro z mem
    simp [active,frozen ok r z mem]
  have eq := congrArg (List.countP active) (List.take_append_drop (2^r) (power cs r))
  rw [List.countP_append,none,Nat.zero_add] at eq
  exact eq.symm

theorem budget {h v : Bytes} {cs : List Cell} (ok : Describes h v cs) (r : Nat) :
    lookups cs r ≤ updates cs.length r := by
  induction r with
  | zero => exact Nat.le_refl _
  | succ r ih =>
    rw [lookups,updates,suffixOnly ok]
    refine Nat.add_le_add ih ?_
    have eq := List.countP_le_length (p := active) (l := (power cs r).drop (2^r))
    rwa [List.length_drop,power_length] at eq

theorem formula {n r : Nat} (small : 2^r ≤ 2*n) :
    updates n r + 2^r = n*r + 1 := by
  induction r with
  | zero => simp [updates]
  | succ r ih =>
    rw [Nat.pow_succ] at small
    have := ih (by omega)
    rw [updates,Nat.pow_succ,Nat.mul_succ n r]
    omega

end RCompress.LZ.Wave

namespace RCompress.LZ.Wave

theorem thresholdCount (cs : List Cell) (k : Nat)
    (threshold : ∀ (i : Nat) c, cs[i]? = some c → (active c ↔ k ≤ i)) :
    cs.countP active = cs.length-k := by
  have prefixNone : (cs.take k).countP active = 0 := by
    refine List.countP_eq_zero.mpr ?_
    intro a mem
    obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp mem
    rw [List.getElem?_take] at hit
    split at hit
    · rw [threshold i a hit];omega
    · contradiction
  have suffixAll : (cs.drop k).countP active = (cs.drop k).length := by
    refine List.countP_eq_length.mpr ?_
    intro a mem
    obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp mem
    rw [List.getElem?_drop] at hit
    exact (threshold _ a hit).mpr (by omega)
  have split := congrArg (List.countP active) (List.take_append_drop k cs)
  rw [List.countP_append,prefixNone,Nat.zero_add,suffixAll,List.length_drop] at split
  exact split.symm

theorem stillActive {n r d i : Nat} {z : Cell}
    (hit : (power (compile (List.replicate n (.back d))) r)[i]? = some z) :
    active z ↔ 2^r*d ≤ i := by
  have lt := (List.getElem?_eq_some_iff.mp hit).choose
  rw [power_length,count,List.length_replicate] at lt
  rw [active,Bool.not_eq_true',← Bool.not_eq_true,terminal,← located hit,
    logarithmic,walked,Cell.address,steps d _ (show i+1 ≤ n from lt)]
  omega

theorem activeCount (n d r : Nat) :
    (power (compile (List.replicate n (.back d))) r).countP active = n-2^r*d := by
  rw [thresholdCount _ (2^r*d) (fun _ _ e => stillActive e),power_length,count,List.length_replicate]

theorem attained (n r : Nat) :
    lookups (compile (List.replicate n (.back 1))) r = updates n r := by
  induction r with
  | zero => rfl
  | succ r ih => rw [lookups,ih,activeCount,Nat.mul_one,updates]

def Skippable (n r k : Nat) :=
  ∀ (xs : List Op) (h v : Bytes), xs.length = n → execute h xs = some v →
    ∀ z ∈ (power (compile xs) r).take k, ready z

theorem sharp (n r k : Nat) : Skippable n r k ↔ min k n ≤ 2^r := by
  constructor
  · intro skip
    by_cases bad : 2^r < min k n
    · let xs := List.replicate n (Op.back 1)
      have len : xs.length = n := List.length_replicate
      have ok : execute [0] xs = some (scalar [0] 1 n) := copied n (by decide) (by decide)
      let table := power (compile xs) r
      have size : table.length = n := by rw [power_length,count,len]
      have hit := List.getElem?_eq_getElem (l := table) (i := 2^r) (by omega)
      have mem : table[2^r]'(by omega) ∈ table.take k := List.mem_iff_getElem?.mpr ⟨2^r,
        by rw [List.getElem?_take,ite_eq_left (by omega)];exact hit⟩
      have yes := skip xs _ _ len ok _ mem
      have no := (stillActive (n := n) (d := 1) (r := r) hit).mpr (by omega)
      simp [active,yes] at no
    · omega
  · rintro short xs h v rfl ok z mem
    obtain ⟨i,hit⟩ := List.mem_iff_getElem?.mp mem
    have pos := (List.getElem?_eq_some_iff.mp hit).choose
    rw [List.length_take,power_length,count] at pos
    apply frozen (description ok) r
    exact List.mem_iff_getElem?.mpr ⟨i,by
      rw [List.getElem?_take,ite_eq_left (by omega)] at hit ⊢;exact hit⟩

end RCompress.LZ.Wave
