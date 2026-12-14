import RCompress.Cost.DonorBound

namespace RCompress.Deflate.Variant.Donor
open PrefixCode RCompress.Deflate.Dynamic

def level8 := List.replicate 254 8 ++ [0,0,8] ++ List.replicate 27 0 ++ [8]

def extremal : Books := ⟨level8,[1],by decide +kernel,by decide +kernel⟩

theorem source_ready : Base extremal := by
  unfold Base CountsOK Legal
  decide +kernel

theorem sharp (x : Choice) (donates : Can extremal x) (split : x.split = true) :
    allotted extremal x = 9 := by
  have present := width_spec donates.2.1
  have mem := List.mem_of_getElem? present.1
  have live : donor extremal x ∈ level8 := mem
  have pos := donates.2.1
  simp [level8,-List.reduceReplicate] at live
  rw [allotted,split]
  change donor extremal x + 1 = 9
  omega

theorem tight :
    (∃ x, Can extremal x ∧ x.split = true) ∧
    ¬ ∃ x, Can extremal x ∧ x.split = true ∧ allotted extremal x < 9 := by
  obtain ⟨x,ok,split,_⟩ := always source_ready
  refine ⟨⟨_,ok,split⟩,?_⟩
  rintro ⟨y,can,yes,lower⟩
  rw [sharp _ can yes] at lower
  contradiction

/-- A full-depth donor cannot itself be subdivided. -/
def deep := (List.range 14).map (·+1) ++ List.replicate 242 0 ++ [15] ++
  List.replicate 27 0 ++ [15,0]

def steep : Books := ⟨deep,[1],by decide +kernel,by decide +kernel⟩

theorem deep_ok : Base steep ∧ ¬ Can steep ⟨284,true⟩ ∧ Can steep ⟨0,true⟩ := by
  unfold Base CountsOK Legal
  decide +kernel

end RCompress.Deflate.Variant.Donor
