import RCompress.Algorithms.Waves.ScheduleTable
import RCompress.Algorithms.Waves.StagePotential

namespace RCompress.LZ.Wave.Local.Traffic

def read (xs : List Op) (w j t : Nat) := if uses w j (distance xs w j t) then 1 else 0

def requests (xs : List Op) (w j : Nat) : Nat → Nat
  | 0 => 0
  | n+1 => requests xs w j n + read xs w j (n+1)

def limit (w j n : Nat) := if 2^(j+1) < w then n-2^j else 0

def queries (xs : List Op) (w d : Nat) :=
  ((List.range d).map (fun j => requests xs w j xs.length)).sum

def maximum (n w d : Nat) :=
  ((List.range d).map (fun j => limit w j n)).sum

variable {xs : List Op} {h v : Bytes} {w j t n : Nat}

theorem necessary (ok : execute h xs = some v) (fit : t ≤ xs.length)
    (use : uses w j (distance xs w j t)) : 2^(j+1) < w ∧ 2^j < t := by
  obtain ⟨ready,needed⟩ := (useful ..).mp use
  have small : distance xs w j t < w := Nat.lt_of_le_of_lt (Nat.le_add_right ..) needed
  have jump := descent ok fit (2^j)
  have pos := (address (w := w) (within xs (2^j) t) small).1
  rw [Nat.pow_succ];omega

theorem bounds (ok : execute h xs = some v) (fit : n ≤ xs.length) (w j : Nat) :
    requests xs w j n ≤ limit w j n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have prev := ih (by omega)
    rw [requests,read]
    split
    next live =>
      have h := necessary ok fit live
      rw [limit,ite_eq_left h.1] at prev ⊢
      omega
    next =>
      unfold limit at prev ⊢
      by_cases high : 2^(j+1) < w
      · rw [ite_eq_left high] at prev ⊢;omega
      · rw [ite_eq_right high] at prev ⊢;omega

theorem one (n w j : Nat) :
    requests (Profile.run n) w j n = limit w j n := by
  have general (t : Nat) (le : t ≤ n) : requests (Profile.run n) w j t = limit w j t := by
    induction t with
    | zero => simp [requests,limit]
    | succ t ih =>
      rw [requests,ih (by omega),read,distance,Profile.run,steps 1 _ le,Nat.mul_one]
      by_cases yes : 2^(j+1) < w
      · rw [limit,limit,ite_eq_left yes,ite_eq_left yes]
        rw [Nat.pow_succ] at yes
        split
        next used =>
          rw [useful,lag] at used
          split at used <;> omega
        next no =>
          rw [useful,lag] at no
          split at no <;> omega
      · rw [limit,limit,ite_eq_right yes,ite_eq_right yes]
        split
        next use => rw [useful] at use;rw [Nat.pow_succ] at yes;omega
        next => rfl
  exact general _ (Nat.le_refl _)

end RCompress.LZ.Wave.Local.Traffic

namespace RCompress.LZ.Wave.Local.Traffic

theorem queries_le {xs : List Op} {h v : Bytes} (ok : execute h xs = some v) (w d : Nat) :
    queries xs w d ≤ maximum xs.length w d := by
  induction d with
  | zero => exact Nat.le_refl _
  | succ d ih =>
    rw [queries,maximum,List.range_succ,List.map_append,List.sum_append,List.map_append,
      List.sum_append]
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
    exact Nat.add_le_add ih (bounds ok (Nat.le_refl _) _ _)

theorem sharp (n w d : Nat) : queries (Profile.run n) w d = maximum n w d := by
  have len : (Profile.run n).length = n := List.length_replicate
  simp only [queries,maximum,len,one]

theorem linear (n w d : Nat) : maximum n w d ≤ d*n := by
  induction d with
  | zero => exact Nat.zero_le _
  | succ d ih =>
    rw [maximum,List.range_succ,List.map_append,List.sum_append,Nat.succ_mul]
    have le : limit w d n ≤ n := by rw [limit];split <;> first | exact Nat.sub_le .. | exact Nat.zero_le _
    simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Nat.add_zero]
    exact Nat.add_le_add ih le

theorem atDyadic (r d n : Nat) (early : d ≤ r-1) (large : 2^d ≤ 2*n) :
    maximum n (2^r) d + (2^d-1) = d*n := by
  induction d with
  | zero => simp [maximum]
  | succ d ih =>
    have step := ih (by omega) (by rw [Nat.pow_succ] at large;omega)
    have activated : 2^(d+1) < 2^r :=
      (Nat.pow_lt_pow_iff_right (by decide)).mpr (by omega)
    have tail : maximum n (2^r) (d+1) = maximum n (2^r) d + (n-2^d) := by
      simp [maximum,List.range_succ,limit,activated]
    rw [tail,Nat.succ_mul,Nat.pow_succ]
    rw [Nat.pow_succ] at large
    have : 0 < 2^d := Nat.pow_pos (by decide)
    omega

end RCompress.LZ.Wave.Local.Traffic

namespace RCompress.LZ.Wave.Local.Traffic

def positive (m : Mode) := decide (0 < m.width)

def trials (menu : List Mode) (f : Fee) (xs : List Op) (i : Nat) :=
  let get := DP.readAt (DP.table menu f xs i)
  menu.filterMap fun m => DP.trial f (i+1) get m (earliest xs m (i+1))

variable {h v : Bytes} {xs : List Op} {i : Nat}

theorem attempted (ok : execute h xs = some v) (lt : i < xs.length)
    (menu : List Mode) (f : Fee) : (trials menu f xs i).length = menu.countP positive := by
  rw [trials,List.length_filterMap_eq_countP]
  apply List.countP_congr
  intro m mem
  simp only [positive,decide_eq_true_eq,DP.trial]
  by_cases yes : 0 < m.width
  · have le := prior ok yes (e := i+1) (Nat.succ_pos _) lt
    have uncapped : i ≤ xs.length := by omega
    have cert := DP.certified menu f uncapped (Nat.le_of_lt_succ le)
    obtain ⟨ts,feasible⟩ := DP.feasible ok mem yes (Nat.le_trans (Nat.le_of_lt_succ le) uncapped)
    obtain ⟨x,found,_⟩ := cert.covers _ feasible
    rw [ite_eq_left le,found]
    exact ⟨fun _ => yes,fun _ => rfl⟩
  · rw [zeroWidth _ _ _ (by omega),ite_eq_right (Nat.lt_irrefl _)]
    simp [yes]

def allTrials (menu : List Mode) (f : Fee) (xs : List Op) :=
  ((List.range xs.length).map (fun i => (trials menu f xs i).length)).sum

theorem count (ok : execute h xs = some v) (menu : List Mode) (f : Fee) :
    allTrials menu f xs = xs.length * menu.countP positive := by
  have replace : (List.range xs.length).map (fun i => (trials menu f xs i).length) =
      (List.range xs.length).map (fun _ => menu.countP positive) :=
    List.map_congr_left (fun _ mem => attempted ok (List.mem_range.mp mem) menu f)
  rw [allTrials,replace,List.map_const',List.sum_replicate_nat,List.length_range]

end RCompress.LZ.Wave.Local.Traffic
