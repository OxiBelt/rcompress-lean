import RCompress.Prefix.SparseBid

namespace RCompress.PrefixCode.Bid

def budget (ws : List Nat) := peak (PM.active ws)-1

variable {ws ls : List Nat} {b n : Nat} {events : List Nat}

theorem sparse_quality (depth : 0 < b) (room : (PM.active ws).length ≤ 2^b)
    (fit : Fits ls b) (accept : PM.Covers ws ls) :
    PM.pathCost ws (sparse ws b) ≤ PM.pathCost ws ls + budget ws := by
  rw [sparse]
  split
  next many =>
    have valid := source depth room many
    obtain ⟨subset,size,live,fee⟩ := PM.projection accept
    have allowed := PM.Fits_sublist fit subset
    have rival : PM.Kraft (PM.active ws).length b (PM.compress ws ls) :=
      ⟨size,allowed.2,by rw [← PM.occupancy (fun _ h => ⟨live _ h,allowed.2 _ h⟩)];exact allowed.1⟩
    have small := bounded valid rival
    rw [(PM.reinsert (weights := ws) (complete valid).size b).2.2.2,← fee,budget]
    omega
  next => exact Nat.le_trans (PM.sparse_min depth room fit accept) (Nat.le_add_right ..)

def train (b n : Nat) (events : List Nat) := sparse (histogram n events) b

theorem quality (depth : 0 < b) (room : n ≤ 2^b) (low : ∀ s ∈ events, s < n)
    (fit : Fits ls b) (active : ∀ s ∈ events, 0 < width ls s) :
    bill (train b n events) events ≤ bill ls events + budget (histogram n events) := by
  have cap : (PM.active (histogram n events)).length ≤ 2^b :=
    Nat.le_trans (PM.active_bound _) (by simpa)
  rw [← histogram_price _ low,← histogram_price ls low]
  exact sparse_quality depth cap fit (fun i h => active _ (occurrence.mp h).2)

end RCompress.PrefixCode.Bid
