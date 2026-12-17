import RCompress.Formats.Shared.Search.Share.StableOpening

namespace RCompress.Shared.Search.Share
open Brotli Brotli.Scalars

namespace Pricing

def batches (targets : List Bytes) (k : Nat) := (List.replicate k targets).flatten

def load (n : Nat) (targets : List Bytes) (js : List Job) :=
  js.map fun j => RowLoad.mk j.rows.length (demand n targets j)

theorem demandScale (n : Nat) (targets : List Bytes) (j : Job) (k : Nat) :
    demand n (batches targets k) j = demand n targets j * k := by
  unfold demand batches
  induction k with
  | zero => simp
  | succ k ih => rw [List.replicate_succ,List.flatten_cons,List.filter_append,
      List.length_append,ih,Nat.mul_succ,Nat.add_comm]

theorem amountScale (w n : Nat) (targets : List Bytes) (k : Nat) (f : Family) (j : Job) :
    (prices {} w n (batches targets k) f).credit j =
      amount w k ⟨j.rows.length,demand n targets j⟩ := by
  simp only [prices,Tariff.credit,Tariff.localFee,charge,demandScale,Nat.one_mul,amount,advantage]

theorem gainScale (w n : Nat) (targets : List Bytes) (k : Nat) (f : Family) (js : List Job) :
    (prices {} w n (batches targets k) f).gain js = surplus w (load n targets js) k := by
  rw [Tariff.gain,fee,surplus,load,List.map_map]
  congr 1
  apply List.map_congr_left
  exact fun j _ => amountScale w n targets k f j

theorem defaultDemand (w n : Nat) (targets : List Bytes) (k : Nat) (f : Family)
    (js : List Job) :
    let t := prices {} w n (batches targets k) f
    active (t.decideFamily js) js ↔ demanded w (load n targets js) k := by
  dsimp only
  rw [Tariff.activates,gainScale,demanded]
  simp [prices]

theorem keepDemand (w n : Nat) (targets : List Bytes) (k : Nat) (f : Family)
    (js : List Job) :
    let t := prices {} w n (batches targets k) f
    active (t.keepTie js) js ↔ sustained w (load n targets js) k := by
  dsimp only
  rw [Tariff.warm,gainScale,sustained]
  simp [prices]

theorem trainedDemand (b : Bank) (n : Nat) (targets : List Bytes) (k : Nat)
    (js : List Job) (f : Family) :
    active (trained {} (batches targets k) b n js) (members js f) ↔
      demanded b.size (load n targets (members js f)) k := by
  have eq := defaultDemand b.size n targets k f (members js f)
  dsimp only at eq
  rw [← eq,uses,uses]
  refine exists_congr fun j => and_congr_right fun mem => ?_
  rw [trained,chosenOn mem]

end Pricing

end RCompress.Shared.Search.Share
