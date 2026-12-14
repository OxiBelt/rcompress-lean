import RCompress.Prefix.ThresholdSIMD

namespace RCompress.PrefixCode.Threshold
open Wire

/-- Width one through ten, in order. Depth zero (open) and
    depth eleven (closed) are implicit. -/
def levels := (List.range 10).map Nat.succ

def fields (ws : List Nat) (ks : List Nat) : Bits :=
  ks.flatMap fun k => low (bits k) (openAt ws k)

def unpackRow : List Nat → Bits → Option (List UInt8)
  | [],bs => if bs = [] then some [] else none
  | k :: ks,bs => do
    let (x,rest) ← readLow (bits k) bs
    let xs ← unpackRow ks rest
    return x.toUInt8 :: xs

def pack (ws : List Nat) : BitVec 56 := BitVec.ofNat 56 (value (fields ws levels))
def load (v : BitVec 56) := ((unpackRow levels (low 56 v.toNat)).getD []).toArray

variable {ws ks : List Nat}

theorem length (ws ks : List Nat) :
    (fields ws ks).length = (ks.map bits).sum := by
  unfold fields
  induction ks <;> simp_all

theorem size (ws : List Nat) : (fields ws levels).length = 56 := by
  rw [length]; decide +kernel

theorem exact (full : Full ws) (cap : ∀ k ∈ ks, k ≤ 10) :
    unpackRow ks (fields ws ks) = some (ks.map fun k => (openAt ws k).toUInt8) := by
  induction ks with
  | nil => rfl
  | cons k ks ih =>
    obtain ⟨top,rest⟩ := List.forall_mem_cons.mp cap
    rw [show fields ws (k::ks) = low (bits k) (openAt ws k) ++ fields ws ks by rfl]
    simp [unpackRow,readLow_emit (field full top),ih rest]

theorem roundtrip (full : Full ws) : load (pack ws) = row ws := by
  have lt := value_bound (fields ws levels)
  rw [size] at lt
  have cap : ∀ k ∈ levels, k ≤ 10 := by
    intro k mem
    obtain ⟨i,here,rfl⟩ := List.mem_map.mp mem
    exact List.mem_range.mp here
  have inv := low_value (fields ws levels)
  rw [size] at inv
  rw [load,pack,BitVec.toNat_ofNat,Nat.mod_eq_of_lt lt,inv,exact full cap]
  simp [row,levels,Function.comp_def]

/-- A witness for the high bit in every position. -/
def high (k : Nat) :=
  if k ≤ 7 then List.replicate 256 8
  else (List.range (k-6)).map Nat.succ ++ List.replicate 128 (k+1)

theorem attainable {k : Nat} (mem : k ∈ levels) :
    Full (high k) ∧ openAt (high k) k = 2^(bits k-1) := by
  have witness : levels.all (fun i => decide (Full (high i)) &&
      openAt (high i) i == 2^(bits i-1)) = true := by
    decide +kernel
  simpa only [Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] using
    List.all_eq_true.mp witness k mem

/-- Optimal for direct, separately-sized unsigned integer fields.
    This lower bound makes no claim about jointly coded rows. -/
theorem minimum (budget : Nat → Nat)
    (enough : ∀ ys, Full ys → ∀ k ∈ levels, openAt ys k < 2^budget k) :
    56 ≤ (levels.map budget).sum := by
  have each : ∀ k ∈ levels, bits k ≤ budget k := by
    intro k hit
    obtain ⟨valid,eq⟩ := attainable hit
    have lt := enough _ valid k hit
    rw [eq] at lt
    by_cases bad : bits k ≤ budget k
    · exact bad
    have := Nat.pow_le_pow_right (by decide : 0 < 2) (show budget k ≤ bits k-1 by omega)
    omega
  have total (is : List Nat) (ok : ∀ k ∈ is, bits k ≤ budget k) :
      (is.map bits).sum ≤ (is.map budget).sum := by
    induction is with
    | nil => exact Nat.zero_le _
    | cons k ks ih =>
      obtain ⟨a,b⟩ := List.forall_mem_cons.mp ok
      exact Nat.add_le_add a (ih b)
  exact total levels each

end RCompress.PrefixCode.Threshold
