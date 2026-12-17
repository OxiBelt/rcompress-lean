import RCompress.Formats.Brotli.Snapshots.Order.ShortDeployment

namespace RCompress.Brotli.Snapshots.OrderDP

namespace Pages
open Wire

namespace Tail

namespace Witness

def pairPage := [0,1] ++ List.replicate 14 0
def common := List.range 8 ++ List.range 8
def allPage := List.range 9 ++ List.replicate 7 0
def endPage := List.replicate 4 8
def specimen : Family := ⟨[pairPage,common] ++ List.replicate 14 allPage,endPage⟩
def row := specimen.earlier.flatten ++ specimen.terminal

def lead := 8 :: List.range 8
def interior := [0,1,8,2,3,4,5,6,7]
def trail := List.range 9

theorem length : row.length = 260 ∧ specimen.pages = 17 := by decide +kernel

theorem split : family 2 row = specimen := by
  have mk {a b : List (List Nat)} {x y : List Nat} (p : a = b) (q : x = y) :
      Family.mk a x = Family.mk b y := by rw [p,q]
  apply mk
  · decide +kernel
  · decide +kernel

theorem admitted : row ⊆ List.range 9 := by decide +kernel

theorem valid : specimen.Valid 9 := by
  rw [←split]
  exact Tail.valid (by decide) admitted

theorem orders : lead.Perm (List.range 9) ∧ interior.Perm (List.range 9) ∧
    trail.Perm (List.range 9) := by decide +kernel

theorem points :
    specimen.point lead = ⟨62,0⟩ ∧ specimen.point interior = ⟨61,2⟩ ∧
    specimen.point trail = ⟨60,4⟩ := by decide +kernel

theorem actual : emitted 2 row lead = 137 ∧ emitted 2 row interior = 136 ∧
    emitted 2 row trail = 137 := by
  have pos : 0 < 2 := by decide
  simp only [emitted,physical pos,split,Family.price,points.1,points.2.1,points.2.2]
  decide +kernel

end Witness

end Tail

end Pages

end RCompress.Brotli.Snapshots.OrderDP
