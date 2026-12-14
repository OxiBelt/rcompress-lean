import RCompress.Cost.AliasFee

namespace RCompress.Deflate.Variant.Examples
open Wire PrefixCode RCompress.Deflate.Dynamic

def comb (x y : Nat) := ((List.range 13).map (·+2))++List.replicate 243 0++
  [15]++List.replicate 27 0++[x,y]

def short284 : Books := ⟨comb 1 15,[1],by decide +kernel,by decide +kernel⟩
def short285 : Books := ⟨comb 15 1,[1],by decide +kernel,by decide +kernel⟩
def missing285 : Books :=
  ⟨List.replicate 256 0++[1]++List.replicate 27 0++[1],[1],by decide +kernel,by decide +kernel⟩

theorem feasible (b : Books) (choice : b = short284 ∨ b = short285 ∨ b = missing285) :
    (∃ bits, write .complete b menu = some bits ∧ HeaderSpec .complete b bits) ∧ shared b 1 := by
  have sizes : CountsOK b := by
    rcases choice with rfl|rfl|rfl <;> unfold CountsOK <;> decide +kernel
  have legal : Legal .complete b.literals b.distances := by
    rcases choice with rfl|rfl|rfl <;> decide +kernel
  refine ⟨write_exists sizes legal,by decide,by decide,?_⟩
  change 0 < width b.distances (Band.find 1 offsets)
  rcases choice with rfl|rfl|rfl <;> decide +kernel

theorem extremes (d : Nat) :
    (standard short284 d).length = (alternate short284 d).length+9 ∧
    (alternate short285 d).length = (standard short285 d).length+19 ∧
    saving short284 = 9 ∧ saving short285 = 0 := by
  have shape : ordinary short284 = 15 ∧ extension short284 = 1 ∧ ordinary short285 = 1 ∧
      extension short285 = 15 ∧ saving short284 = 9 ∧ saving short285 = 0 := by decide +kernel
  simp only [std_cost,alt_cost];omega

theorem absent :
    Event missing285.ll missing285.dd (some (.copy 1 258)) (alternate missing285 1) ∧
    ∀ bs, ¬ ItemSpec missing285.ll missing285.dd (some (.copy 1 258)) bs :=
  required (feasible _ (Or.inr (Or.inr rfl))).2 (by decide +kernel) (by decide +kernel)

end RCompress.Deflate.Variant.Examples
