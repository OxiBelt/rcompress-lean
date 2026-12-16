import RCompress.Formats.Deflate.Learned.LearnedRunSequence

namespace RCompress.Deflate.Learned.Run
open LZ Wave Wave.Joint Wave.Direct

/-- z full/started issues include k chains and c+1 possible literal runs. -/
theorem arithmetic (w k z c m j : Nat) (wide : 0 < w) (relation : z = 9*k+1+c)
    (seed : z ≤ j) (lanes : z+m+k*(9*(w-1)) ≤ j*w) :
    z + (m-c*(w-1))/w ≤ j := by
  by_cases ends : m ≤ c*(w-1)
  · rw [Nat.sub_eq_zero_of_le ends,Nat.zero_div,Nat.add_zero]
    exact seed
  have distance : z*w = z + k*(9*(w-1)) + (w-1) + c*(w-1) := by
    have split : z*w = z*(w-1)+z := by rw [← Nat.mul_succ,show (w-1).succ = w by omega]
    rw [split,relation,Nat.add_mul,Nat.add_mul,Nat.one_mul,
      Nat.mul_comm 9 k,Nat.mul_assoc k 9 (w-1)]
    omega
  have residual : z*w+(m-c*(w-1)) ≤ j*w+(w-1) := by omega
  have high : (m-c*(w-1))/w < j-z+1 := by
    rw [Nat.div_lt_iff_lt_mul wide,Nat.succ_mul,Nat.sub_mul]
    have ordered := Nat.mul_le_mul_right w seed
    omega
  omega

variable {w : Nat}

theorem affordable (wide : 0 < w) (f : Bool) {k : Nat} (le : k ≤ 7)
    (j : Nat) (ok : Fits f w k j) :
    Period.cost w 1 (place f w k) ≤ j := by
  obtain ⟨seed,lanes⟩ := ok
  cases f with
  | true =>
    change 1+10*k ≤ j at seed
    change 71 + k*(9*(w-1)) ≤ j*w at lanes
    change (Period.fold w 1 (offer (Direct.start w) w) (spread w k (70-10*k))).issued ≤ j
    rw [offer,ite_eq_right (show ¬(Direct.start w).used < w from Nat.lt_irrefl _)]
    change (Period.fold w 1 ⟨1,1⟩ (spread w k (70-10*k))).issued ≤ j
    rw [spread_cost wide]
    exact arithmetic w k (1+10*k) k (70-10*k) j wide (by omega) seed (by omega)
  | false =>
    cases k with
    | zero =>
      change 70+0*(9*(w-1)) ≤ j*w at lanes
      have positive : 1 ≤ j := by
        cases j with
        | zero => simp at lanes
        | succ => omega
      change (Period.fold w 1 (offer (Direct.start w) w) (lits 69)).issued ≤ j
      rw [offer,ite_eq_right (show ¬(Direct.start w).used < w from Nat.lt_irrefl _)]
      change (Period.fold w 1 ⟨1,1⟩ (lits 69)).issued ≤ j
      rw [last_literals wide]
      simpa using arithmetic w 0 1 0 69 j wide rfl positive lanes
    | succ k =>
      change (Period.fold w 1 (Period.token w 1 (Direct.start w) (.copy 1 10))
        (spread w k (70-10*(k+1)))).issued ≤ j
      rw [Run.jump w wide _ wide,spread_cost wide]
      change 0+10*(k+1) ≤ j at seed
      change 70+(k+1)*(9*(w-1)) ≤ j*w at lanes
      exact arithmetic w (k+1) (10+10*k) k (70-10*(k+1)) j wide (by omega)
        (by omega) (by omega)

theorem ready {ts : List Token} (ok : Allowed ts) :
    Rebase.required ts ≤ 1 := by
  induction ts with
  | nil => exact Nat.zero_le _
  | cons t ts ih =>
    obtain ⟨one,tail⟩ := List.forall_mem_cons.mp ok
    refine split_history.mpr ⟨?_,ih tail⟩
    rcases one with rfl|rfl <;> rfl

theorem attain (wide : 0 < w) (f : Bool) {k : Nat} (le : k ≤ 7) :
    Physical (book f) (atWidth f w) ((book f).raw (place f w k))
      (place f w k) (232-k) (floor f w k) := by
  obtain ⟨source,allowed,ct⟩ := generated f w le
  have supported : (book f).Supported (place f w k) := by
    apply ((book f).supported_iff source).mp
    intro t mem
    rcases allowed t mem with rfl|rfl <;> cases f <;> decide +kernel
  have spell := Learned.emit source supported
  have prog := Rebase.maximal source (ready allowed)
  obtain ⟨sched,len,_⟩ := Direct.optimal (Direct.live (prog.read source) wide)
  have real : Physical (book f) (atWidth f w) ((book f).raw (place f w k))
      (place f w k) ((book f).bitCount (place f w k)) (Period.cost w 1 (place f w k)) :=
    ⟨spell,_,prog,_,sched,len.trans (Period.result source wide _).symm⟩
  have facts := necessary wide real
  rw [ct] at facts
  have eq := Nat.le_antisymm (affordable wide f le _ ((floor_iff wide).mp (Nat.le_refl _)))
    ((floor_iff wide).mpr facts.2.2)
  rwa [eq,show (book f).bitCount (place f w k) = 232-k by omega] at real

end RCompress.Deflate.Learned.Run
