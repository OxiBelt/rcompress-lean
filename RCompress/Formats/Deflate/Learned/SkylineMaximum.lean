import RCompress.Formats.Deflate.Learned.SkylineSolver
import RCompress.Formats.Deflate.Learned.LearnedProfiles

namespace RCompress.Deflate.Learned.Skyline.Schedule
open LZ Wave Wave.Joint RCompress.Deflate.Dynamic JointFixed.Calendar

def get (n : Nat) : Token → Option Nat
  | .copy d k => if n = k then some d else none
  | _ => none

theorem peel (ds : List Nat) (n k : Nat) :
    (ds.map (fun d => Token.copy d k)).filterMap (get n) = if n = k then ds else [] := by
  induction ds with
  | nil => simp
  | cons d ds ih =>
    simp only [List.map_cons,List.filterMap_cons,get,ih]
    by_cases same : n = k <;> simp [same]

theorem layer (b : Books) (w top n : Nat) (q : Table) (m : Method)
    {k : Nat} (fit : k ≤ top+1) :
    (run b w top q m k).tokens.filterMap (get n) =
      if n ≤ top ∧ top+1 ≤ n+k ∧ present b n then bucket b w top q n else [] := by
  induction k with
  | zero =>
    rw [ite_eq_right (by omega : ¬(n ≤ top ∧ top+1 ≤ n+0 ∧ present b n))]
    rfl
  | succ k ih =>
    rw [advance,List.filterMap_append,ih (by omega)]
    by_cases eq : n = top-k
    · subst n
      have same : top+1-(top-k) = k+1 := by omega
      have tooEarly : ¬top+1 ≤ top-k+k := by omega
      cases yes : present b (top-k) <;>
        simp [peel,-List.filterMap_map,bucket,same,Nat.sub_le,show top+1 ≤ top-k+(k+1) by omega,tooEarly]
    · have iff : (n ≤ top ∧ top+1 ≤ n+k ∧ present b n) ↔
          (n ≤ top ∧ top+1 ≤ n+(k+1) ∧ present b n) := by
        have notHere : n+k ≠ top := by omega
        exact and_congr Iff.rfl (and_congr (by omega) Iff.rfl)
      by_cases same : n ≤ top ∧ top+1 ≤ n+k ∧ present b n
      · rw [ite_eq_left same,ite_eq_left (iff.mp same)]
        cases present b (top-k) <;> simp [peel,-List.filterMap_map,eq]
      · rw [ite_eq_right same,ite_eq_right (mt iff.mpr same)]
        cases present b (top-k) <;> simp [peel,-List.filterMap_map,eq]

theorem length_bound (b : Books) (w : Nat) (ds : List Nat) :
    (Skyline.select b w ds).length ≤ slots w := by
  have ok := Bank.collected b w ds
  exact Nat.le_trans (subset b w _ _ _).length_le ok.2.1

theorem bound (b : Model) (r : Request) (m : Method) (i n : Nat) :
    ((edges b r m i).filterMap (get n)).length ≤ slots r.width := by
  have lit : (literals b r i).filterMap (get n) = [] := by
    apply List.filterMap_eq_nil_iff.mpr
    intro z hit
    obtain ⟨_,_,rfl⟩ := List.mem_map.mp (List.mem_filter.mp hit).1
    rfl
  rw [edges,List.filterMap_append,lit,List.nil_append,copies,
    layer _ _ _ _ _ _ (by omega : JointFixed.Sweep.top r i-2 ≤ JointFixed.Sweep.top r i+1)]
  split
  · exact length_bound ..
  · exact Nat.zero_le _

theorem root : get 3 = rootKeys := by
  funext t
  cases t with
  | lit => rfl
  | copy d n =>
    rw [get]
    by_cases eq : 3 = n
    · subst n;rfl
    rw [ite_eq_right eq]
    unfold rootKeys
    split <;> simp_all

theorem sharp (m : Method) {w : Nat} (wide : 0 < w) (sat : w ≤ 16385) :
    ((edges Extreme.model (request w) m (history w).length).filterMap rootKeys).length = slots w := by
  apply Nat.le_antisymm
  · rw [← root]
    exact bound ..
  · have room : 2*w-2 ≤ (request w).work.cap := by change 2*w-2 ≤ 32768;omega
    exact unavoidable wide sat (picker Extreme.model (request w) m wide room)

end RCompress.Deflate.Learned.Skyline.Schedule
