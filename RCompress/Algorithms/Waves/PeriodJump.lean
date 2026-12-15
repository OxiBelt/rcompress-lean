import RCompress.Algorithms.Waves.DirectJump
import RCompress.Algorithms.Waves.ShortcutLimit

namespace RCompress.LZ.Wave.Direct.Period
open Shortcut

def part (cap d i n : Nat) :=
  (List.range' i n).map (fun j => Op.back (offset cap d j))

def steady (w cap d : Nat) := min w (ceiling cap d)

def free (w d : Nat) (a : Carry) := min w d - a.used

def transfer (w cap d n : Nat) (a : Carry) :=
  let f := free w d a
  if n ≤ f then Carry.mk a.issued (a.used+n)
  else charge a (steady w cap d) (n-f-1)

variable {w cap d i n : Nat} {a : Carry}

theorem positive (wide : 0 < w) (pos : 0 < d) (cap : Nat) :
    0 < steady w cap d :=
  Nat.lt_min.mpr ⟨wide,Nat.lt_of_lt_of_le pos (Nat.le_max_left ..)⟩

theorem next (cap : Nat) (pos : 0 < d) (inside : a.used ≤ i) :
    offer a (min w (offset cap d i)) = offer a (steady w cap d) := by
  have more := (direct_bound pos i).1
  have eq : (a.used < min w (offset cap d i)) = (a.used < steady w cap d) := by
    rw [whole,steady];apply propext;omega
  simp only [offer,eq]

/-- A wave started inside the copy cannot see a local seed before
    the start of the wave. Its effective capacity is constant. -/
theorem suffix (n cap : Nat) (wide : 0 < w) (pos : 0 < d) (inside : a.used ≤ i) :
    scan w a (part cap d i n) = jump a (steady w cap d) n := by
  induction n generalizing a i with
  | zero => rw [zero];rfl
  | succ n ih =>
    rw [part,List.range'_succ,List.map_cons,scan,List.foldl_cons,← scan,← part,
      put,capacity,next cap pos inside,front a (positive wide pos cap)]
    apply ih
    rw [offer];split <;> dsimp only <;> omega

theorem head (le : n ≤ d) (cap : Nat) :
    part cap d 0 n = List.replicate n (.back d) := by
  rw [List.eq_replicate_iff]
  refine ⟨by simp [part],?_⟩
  intro x hit
  obtain ⟨j,mem,rfl⟩ := List.mem_map.mp hit
  have bound := (List.mem_range'_1.mp mem).2
  have small : j < d := by omega
  simp [offset,periods,Nat.div_eq_of_lt small]

end RCompress.LZ.Wave.Direct.Period

namespace RCompress.LZ.Wave.Direct.Period
open Shortcut

variable {w cap d i n : Nat} {a : Carry}

theorem divide (cap d n : Nat) (split : i ≤ n) :
    copy cap d n = part cap d 0 i ++ part cap d i (n-i) := by
  have eq := List.range'_append (s := 0) (m := i) (n := n-i) (step := 1)
  rw [Nat.one_mul,Nat.zero_add,Nat.add_sub_cancel' split] at eq
  rw [copy,List.range_eq_range',← eq,List.map_append]
  rfl

theorem charged {k : Nat} (a : Carry) (pos : 0 < k) (j : Nat) :
    jump ⟨a.issued+1,1⟩ k j = charge a k j := by
  induction j with
  | zero => rw [zero,charge,Nat.zero_div,Nat.zero_mod,Nat.add_zero]
  | succ j ih => rw [step _ pos,ih,successor _ pos]

theorem transfer_eq (cap n : Nat) (wide : 0 < w) (pos : 0 < d) (live : 0 < a.used) :
    transfer w cap d n a = scan w a (copy cap d n) := by
  let f := free w d a
  have grip : f = min w d - a.used := rfl
  have first : f+1 ≤ d := by omega
  have legal : 0 < capacity w (.back d) := Nat.lt_min.mpr ⟨wide,pos⟩
  have full (j : Nat) (fit : j ≤ d) :
      scan w a (part cap d 0 j) = jump a (min w d) j := by
    rw [head fit,constant a legal];rfl
  rw [transfer]
  split
  next short =>
    have same : copy cap d n = part cap d 0 n := by rw [copy,part,List.range_eq_range']
    have le : n ≤ f := short
    rw [same,full n (by omega),jump,ite_eq_left (by omega : n ≤ min w d-a.used)]
  next long =>
    have lt : f < n := Nat.lt_of_not_ge long
    have pay : jump a (min w d) (f+1) = ⟨a.issued+1,1⟩ := by
      rw [jump,ite_eq_right (by omega : ¬f+1 ≤ min w d-a.used),charge,
        show f+1-(min w d-a.used)-1 = 0 by omega,Nat.zero_div,Nat.zero_mod,Nat.add_zero]
    rw [divide cap d n lt,append,full _ first,pay,
      suffix _ _ wide pos (by dsimp only;omega),charged a (positive wide pos cap)]
    exact congrArg _ (Nat.sub_add_eq n f 1).symm

end RCompress.LZ.Wave.Direct.Period
