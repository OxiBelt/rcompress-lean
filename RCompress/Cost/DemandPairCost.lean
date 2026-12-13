import RCompress.Algorithms.Demand.DemandBoth

namespace RCompress.LZ.Demand

def jobs (cap : Nat) (ts : List Token) (b n : Nat) :=
  (solve cap b ts (last (b+n))).plan.length

/-- The fused traversal uses the narrower recovery width. It may do
    more CRC evaluations. It always plans fewer or equal positions in
    total. -/
theorem comparing {h x : Bytes} {p : Limits} {ts : List Token} (valid : Expands p h ts x) :
    let left := jobs reflected.width ts h.length x.length
    let right := jobs paired.width ts h.length x.length
    let together := jobs (bothModes reflected paired).width ts h.length x.length
    ts.length ≤ left ∧ left ≤ together ∧ right = together ∧ together ≤ x.length ∧
      together + ts.length ≤ left+right := by
  have goal : ∀ i ∈ last (h.length+x.length), i ≤ h.length+x.length :=
    fun _ mem => Nat.le_of_eq (last_iff.mp mem)
  have a := exact valid reflected.width goal
  have b := exact valid paired.width goal
  have f := (floor valid a (last_iff.mpr rfl)).2
  have l := (savings b a (by change 2 ≤ 4;decide)).1
  exact ⟨f,l,rfl,b.output valid goal,Nat.add_comm .. ▸ Nat.add_le_add_right f _⟩

end RCompress.LZ.Demand
