import RCompress.Formats.Zstd.HeaderSchedule

namespace RCompress.Zstd.Retarget.Archive
open SeriesCost

def mandatory (count : Nat) : Task :=
  ⟨⟨1024,httpMax,count,0,false⟩,preserve (some count)⟩

def twoCounts := [mandatory 1025,mandatory 1026]

def flexible : List Task :=
  [⟨⟨1025,httpMax,1031,0,false⟩,anyForm⟩,⟨⟨1110,httpMax,1111,0,false⟩,anyForm⟩]

theorem attained :
    (synchronize flexible).length = 2 ∧
    Bill.mk 14 1111 ∈ synchronize flexible ∧ Bill.mk 12 1152 ∈ synchronize flexible := by
  decide +kernel

theorem invalid_shortcut :
    (synchronize twoCounts).length = 3 ∧
    Bill.mk 16 1024 ∈ synchronize twoCounts ∧
    Bill.mk 15 1025 ∈ synchronize twoCounts ∧
    Bill.mk 14 1026 ∈ synchronize twoCounts ∧
    (pair fee rounded (twoCounts.map Task.options)).length = 1 := by
  decide +kernel

end RCompress.Zstd.Retarget.Archive
