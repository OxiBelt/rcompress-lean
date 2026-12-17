import RCompress.Formats.Shared.Search.Share.JointThreshold
import RCompress.Formats.Shared.Search.Share.PreparedRefinement

namespace RCompress.Shared.Search.Share
open Brotli Brotli.Scalars

namespace Pricing

namespace Witness

def words : Words := ⟨1::List.replicate 27 0,[65,65,65,65,97,98,99,100]⟩
def ops : Recipes :=
  ⟨[[1],[2]],[⟨1,2,22⟩,⟨1,2,22⟩,⟨1,2,22⟩,⟨0,2,22⟩],[1,2,3,0]⟩
def file : Shared.File := ⟨[],[words],[ops],[⟨0,0⟩],none⟩
def dictionary : Dictionary := ⟨words.expand,ops.expand⟩
def work : List Bytes := [1,65,65,65,65]::List.replicate 9 [2,66,66,66,66]
def jobsHere := jobs dictionary.transforms
def group := members jobsHere (.moving true)

theorem valid : file.Valid false := by
  have eq : Shared.File.read false file.put = some file := by decide +kernel
  exact (Shared.File.read_iff.mp eq).1

theorem compiled (s : Standard) : (file.compile s).order 0 = some [dictionary] := rfl

theorem live : ∀ x ∈ work, ∃ i < 8, dictionary.get 4 i = some x := by
  have a : dictionary.get 4 6 = some [1,65,65,65,65] := by decide +kernel
  have b : dictionary.get 4 0 = some [2,66,66,66,66] := by decide +kernel
  intro x h
  simp only [work,List.mem_cons,List.mem_replicate] at h
  rcases h with rfl|⟨_,rfl⟩
  · exact ⟨6,by decide,a⟩
  · exact ⟨0,by decide,b⟩

theorem loaded : load 4 work group = alternating := by decide +kernel

theorem flip (k : Nat) :
    active (trained {} (batches work k) (Search.band dictionary 4) 4 jobsHere) group ↔
      k = 1 ∨ 3 ≤ k := by
  rw [group,trainedDemand,← group,loaded]
  exact exactGap k

theorem smooth (k : Nat) :
    let t := prices {} 2 4 (batches work k) (.moving true)
    active (t.keepTie group) group ↔ 0 < k := by
  have h := keepDemand 2 4 work k (.moving true) group
  rw [loaded,bridged] at h
  exact h

end Witness

end Pricing

end RCompress.Shared.Search.Share
