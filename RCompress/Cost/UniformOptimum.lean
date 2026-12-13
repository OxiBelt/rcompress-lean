import RCompress.Formats.Brotli.FlatTiny

namespace RCompress.Brotli.Run.FlatCost
open Wire PrefixCode Collapse

def issueTiny (n d : Nat) := d ≤ 2 ∧ tinyFee n d ≤ optimum d

instance (n d : Nat) : Decidable (issueTiny n d) := by unfold issueTiny;infer_instance

def header (n d : Nat) := if issueTiny n d then tiny n d else packed d
def size (n d : Nat) := if d ≤ 2 then min (tinyFee n d) (optimum d) else optimum d

variable {n d : Nat} {c : Code} {xs : Bits}

theorem orders_bound {k : Nat} {ss is : List Nat} (hit : is ∈ Tiny.orders k ss) :
    is.length = k := by
  induction k generalizing ss is with
  | zero => simp [Tiny.orders] at hit;rw [hit];rfl
  | succ k ih =>
    obtain ⟨_,_,found⟩ := List.mem_flatMap.mp hit
    obtain ⟨_,h,rfl⟩ := List.mem_map.mp found
    rw [List.length_cons,ih h]

theorem simple_size (pos : 0 < d) (hi : d ≤ 15) (room : 2^d ≤ n)
    (same : Aux.Has c (flat d)) (read : (simple n).run xs = some (c,[])) :
    d ≤ 2 ∧ (low 2 1 ++ xs).length = tinyFee n d := by
  have len : (Tiny.support (flat d)).length = 2^d := by
    have eq : Tiny.support (flat d) = List.range (2^d) := by
      unfold Tiny.support
      rw [flat,List.length_replicate]
      apply List.filter_eq_self.mpr
      intro i m
      have lt := List.mem_range.mp m
      simp [width,lt,pos]
    rw [eq,List.length_range]
  have part := Tiny.accepts_all (capacity pos hi room) same read
  unfold Tiny.simpleWires at part
  dsimp only at part
  split at part
  next small =>
    obtain ⟨ids,mem,hit⟩ := List.mem_flatMap.mp part
    obtain ⟨skew,_,offered⟩ := List.mem_filterMap.mp hit
    have eq := orders_bound mem
    rw [len] at eq small
    have two : d ≤ 2 := by
      by_cases low : d ≤ 2
      · exact low
      have := Nat.pow_le_pow_right (by decide : 0 < 2) (show 3 ≤ d by omega);omega
    refine ⟨two,?_⟩
    rw [Tiny.attempt] at offered
    split at offered
    · obtain ⟨_,_,yes⟩ := Option.bind_eq_some_iff.mp offered
      have wire : low 2 1 ++ simpleBits n ids skew = low 2 1 ++ xs := Option.some.inj yes
      rw [← wire]
      simp only [tinyFee,simpleBits,List.length_append,low_length,putFields_len,eq]
      split <;> simp <;> omega
    · contradiction
  next => contradiction

theorem bound (pos : 0 < d) (hi : d ≤ 15) (room : 2^d ≤ n)
    (same : Aux.Has c (flat d)) (read : (prefixCode n).accepts c xs) :
    size n d ≤ xs.length := by
  have got := (prefixCode n).run_append read []
  rw [List.append_nil,prefixCode,Grammar.run_bind,Grammar.run_field] at got
  obtain ⟨⟨s,data⟩,lead,rest⟩ := Option.bind_eq_some_iff.mp got
  obtain ⟨le,rfl⟩ := readLow_iff.mp lead
  dsimp only at rest
  split at rest
  next simple =>
    subst s
    obtain ⟨tinyFits,price⟩ := simple_size pos hi room same rest
    rw [size,ite_eq_left tinyFits,price]
    exact Nat.min_le_left ..
  next =>
    have cap := complex_bound pos hi (by omega : s ≤ 3) same rest
    rw [List.length_append,low_length,size]
    split <;> omega

theorem best (pos : 0 < d) (hi : d ≤ 15) (room : 2^d ≤ n) :
    (header n d).length = size n d ∧ size n d ≤ 32 ∧
    (prefixCode n).accepts (.regular (directAlphabet d pos)) (header n d) ∧
    BestHeader n (flat d) (header n d) := by
  have made : (prefixCode n).accepts (.regular (directAlphabet d pos)) (header n d) := by
    rw [header]
    split
    next tiny => exact tiny_read pos tiny.1 room
    next => exact achieved pos hi room
  have eq : (header n d).length = size n d := by
    unfold header issueTiny size
    split
    · rw [tiny_size];split <;> omega
    · rw [(form pos hi).1];split <;> omega
  have max : size n d ≤ 32 := by rw [size];have := upper d;split <;> omega
  exact ⟨eq,max,made,⟨_,made,collapse_book pos hi⟩,
    fun _ _ read same => eq.symm ▸ bound pos hi room same read⟩

end RCompress.Brotli.Run.FlatCost
