import RCompress.Algorithms.DepthCorrection

namespace RCompress.PrefixCode.Bid.Repair

def corrected (b h : Nat) (xs ls : List Nat) :=
  (best b h xs ls).map fun m => m.apply ls

def finish (b : Nat) (ls : List Nat) :=
  (fill b ls (2^b-PM.area b ls)).depths

variable {b h : Nat} {fs ls ys : List Nat} {m : Move}

theorem complete (src : Source b fs) (fit : PM.Kraft fs.length b ls) :
    PM.Complete fs.length b (finish b ls) ∧
      PM.pathCost fs (finish b ls) ≤ PM.pathCost fs ls := by
  have ok := result src.weights fit.size (fun _ h => ⟨fit.positive src.size h,fit.depth _ h⟩)
    (2^b-PM.area b ls)
  have budget := Nat.add_sub_of_le fit.space
  have total := ok.consumed.trans budget
  rw [ok.full src.depth src.size budget,Nat.add_zero] at total
  exact ⟨⟨ok.size,ok.legal,(PM.occupancy ok.legal).trans total⟩,ok.cheaper⟩

theorem attainable (same : ls.length = fs.length) (depths : ∀ d ∈ ls, 0 < d ∧ d ≤ b)
    (extra : PM.area b ls = 2^b+h)
    (hit : corrected b h fs ls = some ys) : PM.Kraft fs.length b ys := by
  obtain ⟨z,choice,rfl⟩ := Option.map_eq_some_iff.mp hit
  have move := sound choice
  have result := properties move
  refine ⟨result.2.1.trans same,fun _ m => (positive move depths _ m).2,?_⟩
  omega

theorem charge (debt : 0 < h) (tryOne : Single b h fs ls m) :
    ∃ ys, corrected b h fs ls = some ys ∧ PM.pathCost fs ys ≤ PM.pathCost fs (m.apply ls) := by
  obtain ⟨z,hit,le⟩ := minimal_fee debt tryOne
  exact ⟨_,Option.map_eq_some_iff.mpr ⟨_,hit,rfl⟩,by
    rw [(properties (sound hit)).2.2.1,(properties tryOne).2.2.1]
    exact Nat.add_le_add_left le _⟩

theorem price (debt : 0 < h) (tryOne : Single b h fs ls m) :
    ∃ ys, corrected b h fs ls = some ys ∧ PM.pathCost fs ys ≤ PM.pathCost fs ls + m.fee := by
  rw [← (properties tryOne).2.2.1]
  exact charge debt tryOne

end RCompress.PrefixCode.Bid.Repair
