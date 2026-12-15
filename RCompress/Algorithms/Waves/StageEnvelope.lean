import RCompress.Algorithms.Waves.StagePotential

namespace RCompress.LZ.Wave.Uniform
open Profile

def levels (ts : List Task) := ts.map (fun a => a.mode.stages)

def lower (r n s : Nat) := max (rounds (2^r) n) (n-bonus r s)

variable {xs : List Op} {ts : List Task} {r n s : Nat} {p : Price}

theorem resources (ok : Schedule (menu r) xs ts) (chain : ∀ x ∈ xs, x = Op.back 1) :
    (∀ d ∈ levels ts, d ≤ r) ∧ xs.length ≤ slots (levels ts) := by
  induction ok with
  | nil => exact ⟨by simp [levels],Nat.le_refl _⟩
  | @issue x y m rest yes fit _ ih =>
    obtain ⟨front,back⟩ := List.forall_mem_append.mp chain
    obtain ⟨legal,size⟩ := ih back
    have eq : x = List.replicate x.length (.back 1) := List.eq_replicate_iff.mpr ⟨rfl,front⟩
    have enough := fit.2.2
    rw [eq,uniform,Nat.mul_one] at enough
    rw [List.length_append]
    exact ⟨List.forall_mem_cons.mpr ⟨(options.mp yes).2,legal⟩,Nat.add_le_add enough size⟩

theorem bound (ok : total.Attained (menu r) (run n) p) :
    lower r n p.2 ≤ p.1 := by
  obtain ⟨ts,plan,rfl⟩ := ok
  obtain ⟨all,amount⟩ := resources plan (fun _ h => List.eq_of_mem_replicate h)
  have le := Nat.le_trans amount (ceiling all)
  have count := tasksMin (w := 2^r) (Nat.pow_pos (by decide))
    (fun _ h => Nat.le_of_eq (options.mp h).1) plan
  rw [score]
  simp only [run,levels,List.length_replicate,List.length_map] at le count
  simp only [lower]
  omega

theorem tail_lt (r n : Nat) :
    roundsFor (n%2^r) 1 ≤ r := by
  rw [stages (by decide),Nat.mul_one]
  exact Nat.le_of_lt (Nat.mod_lt _ (Nat.pow_pos (by decide)))

theorem possible (r n : Nat) :
    Profile.budget r n ≤ rounds (2^r) n * r := by
  rw [Profile.budget,divide (Nat.pow_pos (by decide)),Nat.add_mul]
  have := tail_lt r n
  split
  next eq =>
    rw [eq,show roundsFor 0 1 = 0 from rfl,Nat.zero_mul];omega
  next => rw [Nat.one_mul];omega

theorem fit (r n : Nat) : n ≤ rounds (2^r) n + bonus r (Profile.budget r n) := by
  have ok := copied n (h := [0]) (d := 1) (by decide) (by decide)
  have plan := layout r ok
  have witness : total.Attained (menu r) (run n) (rounds (2^r) n,Profile.budget r n) := by
    rw [List.length_replicate] at plan
    exact ⟨_,plan,price r n⟩
  have le := bound witness
  simp only [lower] at le
  omega

end RCompress.LZ.Wave.Uniform

namespace RCompress.LZ.Wave.Uniform
open Profile

variable {r n s t : Nat}

theorem nonzero (less : s < Profile.budget r n) : 0 < r := by
  have := possible r n
  by_cases z : r = 0
  · rw [z,Nat.mul_zero] at this
    rw [z] at less
    omega
  · omega

theorem period (q r : Nat) : q * 2^r = q * gain r + q := by
  rw [← Nat.mul_succ,Nat.succ_eq_add_one,gain_add_one]

theorem cycles (r q : Nat) (pos : 0 < r) : bonus r (q*r) = q*gain r := by
  have ex := Uniform.exact pos q (show 0 < r from pos)
  exact ex

theorem short (less : s < Profile.budget r n) :
    rounds (2^r) n + bonus r s < n := by
  have pos := nonzero less
  have limit := tail_lt r n
  rw [Profile.budget] at less
  rw [divide (Nat.pow_pos (by decide))]
  have total := Nat.div_add_mod n (2^r)
  rw [Nat.mul_comm,period] at total
  by_cases before : s < (n/2^r)*r
  · have le := increasing pos (Nat.le_of_lt before)
    rw [cycles _ _ pos] at le
    split <;> omega
  · let b := s-(n/2^r)*r
    have small : b < roundsFor (n%2^r) 1 := by unfold b;omega
    have missing : 2^b < n%2^r := by
      have large : ¬ roundsFor (n%2^r) 1 ≤ b := by omega
      rw [stages (by decide),Nat.mul_one] at large
      omega
    have eq : s = (n/2^r)*r+b := by unfold b;omega
    rw [eq,Uniform.exact pos _ (show b < r by omega)]
    have count := gain_add_one b
    split <;> omega

theorem shut (r n : Nat) :
    lower r n (Profile.budget r n) = rounds (2^r) n := by
  have := fit r n
  rw [lower];omega

theorem price (less : s < Profile.budget r n) :
    lower r n s = n-bonus r s := by
  have := short less
  rw [lower];omega

theorem strict (inc : s < t) (last : t ≤ Profile.budget r n) :
    lower r n t < lower r n s := by
  have early : s < Profile.budget r n := by omega
  have needed := short early
  have grows := increasing (nonzero early) (Nat.le_of_lt inc)
  rw [lower,lower];omega

end RCompress.LZ.Wave.Uniform
