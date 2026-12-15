import RCompress.Cost.TariffCut

namespace RCompress.Deflate.Describe.Number.Test
open RCompress.Deflate.Dynamic (Metadata)

def edge : Metadata := ⟨257,1,[0,1,7,2,3,4,5,6,7],by decide +kernel⟩

theorem weights : edge.valid .complete ∧ prices edge 0 = 2 ∧ prices edge 17 = 1 ∧
    prices edge 18 = 7 := by
  unfold Metadata.valid
  decide +kernel

theorem sharp (q : Nat) (seed : Bool) :
    Legal (prices edge) 0 seed (138*q+30) ⟨0,0,3,q⟩ ∧
    bill (prices edge) 0 ⟨0,0,3,q⟩ + 2 = bill (prices edge) 0 (pureLong (138*q+30)) := by
  obtain ⟨_,d,a,k⟩ := weights
  have eq : height (138*q+30) = q+1 := by unfold height;omega
  simp [Legal,Counts.least,Counts.most,a,k,bill,pureLong,eq]
  omega

theorem tie (q : Nat) (seed : Bool) :
    Legal (prices edge) 0 seed (138*q+31) ⟨1,0,3,q⟩ ∧
    bill (prices edge) 0 ⟨1,0,3,q⟩ = bill (prices edge) 0 (pureLong (138*q+31)) ∧
    ∀ c, Legal (prices edge) 0 seed (138*q+31) c →
      bill (prices edge) 0 (pureLong (138*q+31)) ≤ bill (prices edge) 0 c := by
  obtain ⟨_,d,a,k⟩ := weights
  have eq : height (138*q+31) = q+1 := by unfold height;omega
  refine ⟨?_,?_,fun _ ok => canonical edge ⟨rfl,by omega,by omega⟩ (by omega) ok⟩
  · simp [Legal,Counts.least,Counts.most,a,k,d];omega
  · simp [bill,k,d,a,pureLong,eq];omega

def fictitious : Prices := fun i => if i = 18 then 7 else 1

theorem edge31 (q : Nat) (seed : Bool) :
    Legal fictitious 0 seed (138*q+31) ⟨1,0,3,q⟩ ∧
    bill fictitious 0 ⟨1,0,3,q⟩ + 1 = bill fictitious 0 (pureLong (138*q+31)) := by
  have eq : height (138*q+31) = q+1 := by unfold height;omega
  simp [Legal,Counts.least,Counts.most,bill,pureLong,eq,fictitious]
  omega

end RCompress.Deflate.Describe.Number.Test
