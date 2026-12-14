import RCompress.Prefix.KeyPolicies
import RCompress.Cost.ProfileCost

namespace RCompress.PrefixCode.Threshold.Mixed
open Slice Enumerate

/-- Count midpoint price evaluations. This measure gives no charge
    for fixed-field extraction or for tag and table accesses. -/
def probes (f : Oracle) (j p b k : Nat) : Nat → Nat
  | 0 => 0
  | r+1 =>
    let (a,i) := Cache.search (f j b) k 0 (min b (2*p)) 0 8
    Cache.probes (f j b) k 0 (min b (2*p)) 8 + probes f (j+1) a (b-a) i r

theorem probe_bound (f : Oracle) (j p b k r : Nat) : probes f j p b k r ≤ r*8 := by
  induction r generalizing j p b k with
  | zero => exact Nat.zero_le _
  | succ r ih =>
    rw [probes]
    cases Cache.search (f j b) k 0 (min b (2*p)) 0 8 with
    | mk a i =>
      have := Cache.bound (f j b) k 0 (min b (2*p)) 8
      have := ih (j+1) a (b-a) i
      rw [Nat.succ_mul r 8]
      dsimp only
      omega

def shortCount (keys : List Signature) :=
  keys.countP (fun x => decide (x.val.sum ≤ 135))

theorem traffic (p : Plan) (ready : Ready p) (keys : List Signature) :
    (keys.flatMap (fun x => put p x.val)).length + shortCount keys = 5*keys.length := by
  induction keys with
  | nil => rfl
  | cons x xs ih =>
    unfold shortCount at *
    rw [List.flatMap_cons,List.length_append,(rank_exact ready x.property).2.2,
      List.countP_cons,List.length_cons]
    simp only [decide_eq_true_eq]
    split <;> omega

end RCompress.PrefixCode.Threshold.Mixed
