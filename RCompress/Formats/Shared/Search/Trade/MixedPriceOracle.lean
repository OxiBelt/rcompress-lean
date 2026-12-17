import RCompress.Formats.Shared.Search.Trade.StorageSelection

namespace RCompress.Shared.Search.Trade
open Brotli Share

namespace Unsupported

def words : Words := ⟨2::List.replicate 27 0,
  [65,65,65,65,66,66,66,66,67,67,67,67,68,68,68,68]⟩
def ops : Recipes := ⟨[],List.replicate 3 ⟨0,0,22⟩,[0,1,2]⟩
def file : Shared.File := ⟨[],[words],[ops],[⟨0,0⟩],none⟩
def data : Dictionary := ⟨words.expand,ops.expand⟩
def sample : Bytes := [66,66,66,66]

def rates := model (band data 4).size 4 [sample]
def tasks := jobs data.transforms
def plain : Bill := ⟨0,12,0⟩
def posted : Bill := ⟨12,4,250⟩
def projected : Bill := ⟨4,3,272⟩

theorem real : Shared.File.read false file.put = some file ∧
    data.get 4 1 = some sample ∧ data.get 4 4 = some sample := by decide +kernel

theorem costs :
    measure rates tasks (fun _ => .scan) = plain ∧
    measure rates tasks (fun _ => .post) = posted ∧
    measure rates tasks (fun _ => .project) = projected := by decide +kernel

theorem visible : Bill.Efficient (Valid rates tasks) posted := by
  apply (cost_iff (uniqueJobs data.transforms) posted).mp
  apply List.mem_of_getElem? (i := 1)
  decide +kernel

def linear (a b c : Nat) (t : Bill) := a*t.setup+b*t.work+c*t.bits

/-- No nonzero set of nonnegative integer weights can select the
    posted point, even if a tie would count as winning. -/
theorem hidden (a b c : Nat) (positive : 0 < a+b+c) :
    linear a b c plain < linear a b c posted ∨
    linear a b c projected < linear a b c posted := by
  unfold linear plain posted projected
  dsimp only
  omega

theorem unselectable (a b c : Nat) (positive : 0 < a+b+c) :
    ∃ sel, linear a b c (measure rates tasks sel) < linear a b c posted := by
  rcases hidden a b c positive with l|r
  · exact ⟨fun _ => .scan,by rw [costs.1];exact l⟩
  · exact ⟨fun _ => .project,by rw [costs.2.2];exact r⟩

theorem useful :
    measure rates tasks (adapt [sample] 250 Bill.work (band data 4) 4 tasks) = posted := by
  decide +kernel

end Unsupported

end RCompress.Shared.Search.Trade
