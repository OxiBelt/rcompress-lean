import RCompress.Algorithms.Waves.UniformCeiling
import RCompress.Algorithms.Waves.BudgetSearch

namespace RCompress.LZ.Wave.Rebase.Uniform
open Shortcut

def batches (m : Mode) (d n : Nat) :=
  (schedule (reach d m) n).map (Task.mk m)

variable {m : Mode} {d cap n : Nat} {tasks : List Task}

theorem shape (pos : 0 < d) (valid : Schedule [m] (copy cap d n) tasks) :
    Plan (reach (ceiling cap d) m) n (tasks.map Task.lanes) := by
  have h := (exact pos).mp valid
  refine ⟨h.1,?_⟩
  intro x hit
  obtain ⟨t,mem,rfl⟩ := List.mem_map.mp hit
  have ⟨yes,live,le⟩ := h.2 t mem
  rw [List.mem_singleton] at yes
  rw [yes] at le
  exact ⟨live,le⟩

theorem lower (pos : 0 < d) (wide : 0 < m.width)
    (valid : Schedule [m] (copy cap d n) tasks) :
    rounds (reach (ceiling cap d) m) n ≤ tasks.length := by
  have h : 0 < ceiling cap d := Nat.lt_of_lt_of_le pos (Nat.le_max_left ..)
  have enough : 0 < reach (ceiling cap d) m :=
    Nat.lt_min.mpr ⟨wide,Nat.mul_pos (Nat.pow_pos (by decide)) h⟩
  have hit := (shape pos valid).minimal enough
  rwa [List.length_map] at hit

theorem realizes (pos : 0 < d) (wide : 0 < m.width) (cap n : Nat) :
    let k := ceiling cap d
    Schedule [m] (copy cap d n) (batches m k n) ∧
      (batches m k n).length = rounds (reach k m) n := by
  have h : 0 < ceiling cap d := Nat.lt_of_lt_of_le pos (Nat.le_max_left ..)
  have enough : 0 < reach (ceiling cap d) m :=
    Nat.lt_min.mpr ⟨wide,Nat.mul_pos (Nat.pow_pos (by decide)) h⟩
  dsimp only [batches]
  rw [List.length_map,schedule_length enough,exact pos]
  have plan := schedule_valid enough n
  refine ⟨⟨?_,?_⟩,rfl⟩
  · rw [List.map_map]
    change (List.map id (schedule (reach (ceiling cap d) m) n)).sum = n
    rw [List.map_id];exact plan.1
  · intro t hit
    obtain ⟨k,mem,rfl⟩ := List.mem_map.mp hit
    exact ⟨List.mem_singleton.mpr rfl,plan.2 k mem⟩

end RCompress.LZ.Wave.Rebase.Uniform

namespace RCompress.LZ.Wave.Rebase.Uniform
open Shortcut

def price (m : Mode) (d cap n : Nat) := rounds (reach (ceiling cap d) m) n

variable {m : Mode} {d cap n w b a : Nat} {p : Limits} {h out : Bytes}

theorem unit (tasks : List Task) : bill (fun _ => 1) tasks = tasks.length := by
  induction tasks with
  | nil => rfl
  | cons t ts ih =>
    simp only [bill,List.map_cons,List.sum_cons,List.length_cons] at *
    omega

theorem one (valid : Expands p h [.copy d n] out) (wide : 0 < m.width) :
    Within [.copy d n] [m] (fun _ => 1) b cap ↔ d ≤ cap ∧ price m d cap n ≤ b := by
  obtain ⟨first,tail,ok,_,_⟩ := expands_cons.mp valid
  have pos := ok.2.2.1
  have eq : Shortcut.program cap [.copy d n] = copy cap d n := by
    simp only [Shortcut.program,List.flatMap_cons,List.flatMap_nil,List.append_nil,Shortcut.spell]
  constructor
  · rintro ⟨xs,mem,tasks,yes,cheap⟩
    have hit := mem.keeps yes
    rw [eq] at hit
    rw [unit] at cheap
    exact ⟨(Nat.max_le.mp mem.required_le).1,Nat.le_trans (lower pos wide hit) cheap⟩
  · rintro ⟨room,cheap⟩
    obtain ⟨legal,len⟩ := realizes pos wide cap n
    rw [← eq] at legal
    exact ⟨_,maximal valid (Nat.max_le.mpr ⟨room,Nat.zero_le _⟩),_,legal,by rwa [unit,len]⟩

theorem direct (pos : 0 < cap) (le : cap ≤ w) (n : Nat) :
    price ⟨w,0⟩ 1 cap n = rounds cap n := by
  rw [price,reach,ceiling,Nat.div_one,Nat.mul_one,Nat.max_eq_right pos]
  simp only [Nat.pow_zero,Nat.one_mul,Nat.min_eq_right le]

theorem step (pos : 0 < a) (long : a*(a+1) ≤ n) :
    rounds (a+1) n < rounds a n := by
  have cap := LZ.capacity pos n
  have large : a+1 ≤ rounds a n := by
    have h := Nat.le_trans long cap
    rw [Nat.mul_comm a] at h
    exact Nat.le_of_mul_le_mul_right h pos
  have smaller : rounds (a+1) n ≤ rounds a n-1 := by
    rw [rounds_le (Nat.succ_pos _),Nat.mul_succ,Nat.sub_mul,Nat.one_mul];omega
  omega

theorem strict (pos : 0 < a) (lt : a < b) (fit : b ≤ w) (long : (w-1)*w ≤ n) :
    price ⟨w,0⟩ 1 b n < price ⟨w,0⟩ 1 a n := by
  rw [direct (by omega) fit,direct pos (by omega)]
  have grow : a*(a+1) ≤ n := Nat.le_trans (Nat.mul_le_mul (by omega) (by omega)) long
  exact Nat.lt_of_le_of_lt (rounds_antitone (Nat.succ_pos _) lt) (step pos grow)

theorem separate (pos : 0 < a) (lt : a < b) (fit : b ≤ w) (long : (w-1)*w ≤ n)
    (valid : Expands p h [.copy 1 n] out) :
    let fee := price ⟨w,0⟩ 1 b n
    Within [.copy 1 n] [⟨w,0⟩] (fun _ => 1) fee b ∧
      ¬ Within [.copy 1 n] [⟨w,0⟩] (fun _ => 1) fee a := by
  have wide : 0 < (Mode.mk w 0).width := Nat.lt_of_lt_of_le (Nat.lt_trans pos lt) fit
  dsimp only
  rw [one valid wide,one valid wide]
  exact ⟨⟨Nat.lt_trans pos lt,Nat.le_refl _⟩,fun h => Nat.not_le_of_lt (strict pos lt fit long) h.2⟩

end RCompress.LZ.Wave.Rebase.Uniform
