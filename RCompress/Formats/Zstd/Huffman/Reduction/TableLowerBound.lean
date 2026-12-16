import RCompress.Formats.Zstd.Huffman.Reduction.MenuCertificate

namespace RCompress.Zstd.Huffman.Reduction
open Wire FSE Alternating

def menu8 := [5,10,17,21,25,27,29,30].map (fun c => Method.normalized (binaryTable c))

def Covers (ps : List Method) := ∀ j, ∃ p ∈ ps, Reaches p j

def separated (anchors : List Band) :=
  ∀ p ∈ reduced, ∀ i ∈ anchors, ∀ j ∈ anchors, Reaches p i → Reaches p j → i = j

theorem adequate : Covers menu8 := by
  intro j
  obtain ⟨b,_,h,eq⟩ := extract (witnesses j)
  exact ⟨.normalized (selected j),
    List.mem_map.mpr ⟨_,(runs j).2.2.2,rfl⟩,b,h,Nat.le_of_eq eq⟩

theorem boundMenu {anchors : List Band} {ps : List Method}
    (unique : anchors.Nodup) (apart : separated anchors) (yes : Covers ps) :
    anchors.length ≤ ps.length := by
  let f (j : Band) := Classical.choose (yes j)
  have good (j : Band) : f j ∈ ps ∧ Reaches (f j) j := Classical.choose_spec (yes j)
  have inside : anchors.map f ⊆ ps := by
    intro p hit
    obtain ⟨j,_,rfl⟩ := List.mem_map.mp hit
    exact (good j).1
  have distinct : (anchors.map f).Nodup := by
    unfold List.Nodup
    rw [List.pairwise_map]
    apply List.Pairwise.imp_of_mem _ unique
    intro i j first second ne eq
    have hi := project_reaches (good i).2
    have hj := project_reaches (good j).2
    rw [← eq] at hj
    exact ne (apart _ hi.1 _ first _ second hi.2 hj.2)
  simpa using distinct.length_le_of_subset inside

def anchors : List Band := [0,2,3,4,5,6,7,8]

theorem tight (check : separated anchors) :
    Covers menu8 ∧ menu8.length = 8 ∧ ∀ ps, Covers ps → 8 ≤ ps.length := by
  refine ⟨adequate,rfl,fun _ h => ?_⟩
  exact boundMenu (by decide : anchors.Nodup) check h

end RCompress.Zstd.Huffman.Reduction
