import RCompress.Cost.AllowedSlope

namespace RCompress.Deflate.Describe.Number.Cache.Sharp
open RCompress.Deflate.Dynamic (Books CountsOK Metadata)

def gap := List.replicate 11 0
def ll := [4,4,4,4,5] ++ (List.replicate 23 (gap++[5])).flatten ++ List.replicate 4 0
def dd := List.replicate 7 0 ++ [1] ++ gap ++ [2] ++ gap ++ [2]

def books : Books := ⟨ll,dd,by decide +kernel,by decide +kernel⟩

theorem valid : CountsOK books ∧ Dynamic.Legal .complete ll dd ∧
    ll.length = 285 ∧ dd.length = 32 ∧ PrefixCode.width ll 256 = 5 := by
  unfold CountsOK Dynamic.Legal
  decide +kernel

def first : Metadata :=
  ⟨285,32,[0,0,1,0,0,0,0,0,0,3,0,3,0,0,0,3,0,3],by decide +kernel⟩
def next : Metadata :=
  ⟨285,32,[0,0,2,0,0,0,0,0,0,2,0,2,0,0,0,3,0,3],by decide +kernel⟩

theorem tariffs : first.valid .complete ∧ next.valid .complete ∧
    (prices first 16,prices first 17,prices first 0,prices first 18) = (0,0,0,1) ∧
    (prices next 16,prices next 17,prices next 0,prices next 18) = (0,0,0,2) := by
  unfold Metadata.valid
  decide +kernel

def zeros := Joint.group (batches (Joint.input books)) 0

set_option maxRecDepth 4096 in
theorem all_runs : zeros = List.replicate 26 ⟨0,10⟩ := by decide +kernel

theorem high :
    column 0 0 0 zeros 1 = some 208 ∧ column 0 0 0 zeros 2 = some 234 := by
  rw [all_runs]
  decide +kernel

theorem feasible :
    (∃ head, Dynamic.HeaderSpec .complete books head) ∧ Limit (column 0 0 0 zeros) := by
  obtain ⟨_,_,ok⟩ := Dynamic.write_exists (rule := .complete) valid.1 valid.2.1
  exact ⟨⟨_,ok⟩,fits (by decide) (by decide) (by decide) valid.1⟩

end RCompress.Deflate.Describe.Number.Cache.Sharp
