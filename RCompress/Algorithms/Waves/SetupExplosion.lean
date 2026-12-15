import RCompress.Algorithms.Waves.SetupRobust

namespace RCompress.LZ.Wave.Shortcut.Bands.Setup.Binary

def unit (q : Nat) : Job := ⟨4*q,q⟩

def data : Nat → List Job
  | 0 => []
  | n+1 => unit (2^n) :: data n

def source : Nat → List Token
  | 0 => []
  | n+1 => .copy 4 (4*2^n) :: source n

theorem width (n : Nat) : (data n).length = n ∧ (source n).length = n := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih => simp [data,source,ih.1,ih.2]

theorem blocks (q : Nat) : rounds 4 (4*q) = q := by
  apply Nat.le_antisymm
  · rw [rounds_le (by decide : 0 < 4)];omega
  · have := LZ.capacity (by decide : 0 < 4) (4*q)
    omega

theorem model {n cap : Nat} (enough : 2*2^n ≤ cap) :
    jobs 1 cap (source n) = data n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [Nat.pow_succ] at enough
    have pos : 0 < 2^n := Nat.pow_pos (by decide)
    have small : 2^n ≤ cap/4 := by omega
    rw [source,data,jobs,ih (by omega),Rebase.Folded.number (by decide : 0 < 4)
      (by omega : 4 ≤ cap),blocks,Nat.min_eq_right small,Nat.mul_one]
    rfl

theorem valid {p : Limits} {n : Nat} (window : 4 ≤ p.window)
    (low : p.minLength ≤ 4) (high : 2*2^n ≤ p.maxLength)
    {h : Bytes} (enough : 4 ≤ h.length) : ∃ out, Expands p h (source n) out := by
  induction n generalizing h with
  | zero => exact ⟨_,.nil _⟩
  | succ n ih =>
    rw [Nat.pow_succ] at high
    have pos : 0 < 2^n := Nat.pow_pos (by decide)
    let first := periodic h 4 (4*2^n)
    have live : Step p h (.copy 4 (4*2^n)) first :=
      ⟨⟨window,by omega,by omega,by omega⟩,periodic_length,periodic_spec (by decide) enough⟩
    obtain ⟨out,rest⟩ := ih (h := h++first) (by omega) (by rw [List.length_append];omega)
    exact ⟨_,.cons live rest⟩

theorem deficits (q : Nat) (r : Bool) :
    fee (unit q) 3 r - ideal (unit q) 3 = (if r then 0 else q) ∧
    fee (unit q) 5 r - ideal (unit q) 5 = (if r then q else 0) := by
  cases r <;> simp [unit,fee,ideal] <;> omega

end RCompress.LZ.Wave.Shortcut.Bands.Setup.Binary

namespace RCompress.LZ.Wave.Shortcut.Bands.Setup.Binary

theorem sum {n : Nat} {fs : List Bool} (fit : fs.length = (data n).length) :
    loss (data n) 3 fs + loss (data n) 5 fs + 1 = 2^n := by
  induction n generalizing fs with
  | zero =>
    obtain rfl := List.length_eq_zero_iff.mp (show fs.length = 0 from fit)
    rfl
  | succ n ih =>
    cases fs with
    | nil => contradiction
    | cons r rs =>
      have ok : rs.length = (data n).length := Nat.succ.inj fit
      have lower := ih ok
      rw [data,loss_cons _ _ _ ok,loss_cons _ _ _ ok,(deficits ..).1,(deficits ..).2,Nat.pow_succ]
      split <;> omega

theorem digits {n a : Nat} (below : a < 2^n) :
    ∃ fs : List Bool, fs.length = (data n).length ∧ loss (data n) 3 fs = a := by
  induction n generalizing a with
  | zero =>
    rw [Nat.pow_zero] at below
    exact ⟨[],rfl,show 0 = a by omega⟩
  | succ n ih =>
    rw [Nat.pow_succ] at below
    by_cases high : a < 2^n
    · obtain ⟨fs,len,eq⟩ := ih high
      exact ⟨true::fs,congrArg Nat.succ len,by
        rw [data,loss_cons _ _ _ len,(deficits ..).1,eq];simp⟩
    · obtain ⟨fs,len,eq⟩ := ih (a := a-2^n) (by omega)
      exact ⟨false::fs,congrArg Nat.succ len,by
        rw [data,loss_cons _ _ _ len,(deficits ..).1,eq];simp;omega⟩

theorem pairs {a b n : Nat} : (a,b) ∈ points (data n) 3 5 ↔ a+b+1 = 2^n := by
  rw [optimal_points]
  constructor
  · rintro ⟨⟨fs,fit,rfl,rfl⟩,_⟩
    exact sum fit
  · intro target
    obtain ⟨fs,len,first⟩ := digits (by omega : a < 2^n)
    have eq := sum len
    refine ⟨⟨_,len,first,by omega⟩,?_⟩
    rintro x y ⟨r,fit,rfl,rfl⟩ h k
    have := sum fit
    omega

end RCompress.LZ.Wave.Shortcut.Bands.Setup.Binary

namespace RCompress.LZ.Wave.Shortcut.Bands.Setup.Binary

theorem exponential (n : Nat) : (solve 3 5 (data n)).length = 2^n := by
  have same (a : Nat) :
      a ∈ (solve 3 5 (data n)).map Mix.first ↔ a ∈ List.range (2^n) := by
    rw [List.mem_range]
    constructor
    · intro h
      obtain ⟨x,mem,rfl⟩ := List.mem_map.mp h
      have yes : (x.first,x.last) ∈ points (data n) 3 5 := List.mem_map.mpr ⟨_,mem,rfl⟩
      have := pairs.mp yes
      omega
    · intro le
      have yes := pairs.mpr (show a+(2^n-1-a)+1 = 2^n by omega)
      obtain ⟨x,mem,eq⟩ := List.mem_map.mp yes
      exact List.mem_map.mpr ⟨x,mem,(Prod.mk.inj eq).1⟩
  have upper := (distinct (data n) 3 5).1.length_le_of_subset (l₂ := List.range (2^n))
    (fun a => (same a).mp)
  have lower := (List.nodup_range (n := 2^n)).length_le_of_subset
    (l₂ := (solve 3 5 (data n)).map Mix.first) (fun a => (same a).mpr)
  rw [List.length_map,List.length_range] at upper lower
  exact Nat.le_antisymm upper lower

theorem deflate_example :
    (∃ out, Expands ⟨32768,3,258⟩ [1,2,3,4] (source 7) out) ∧
    (solve 3 5 (jobs 1 256 (source 7))).length = 128 := by
  refine ⟨valid (by decide) (by decide) (by decide) (by decide),?_⟩
  rw [model (by decide),exponential]

end RCompress.LZ.Wave.Shortcut.Bands.Setup.Binary
