import RCompress.Experiments.RisingFrames

namespace RCompress.Zstd.Retarget.Archive.Rising

def header (i : Nat) : RawHeader := ⟨⟨0,false,false,false,2⟩,0,0,1025+i⟩
def meaning (i : Nat) : Header := ⟨1024,0,some (1025+i),false⟩
def keep (i : Nat) := wire (i/1024+1) (i%1024)
def sourceBytes (i : Nat) := (header i).bytes ++ keep i
def plain (i : Nat) : Bytes := List.replicate (1025+i) 0
def entry (i : Nat) := Piece.standard ⟨meaning i,(rise i).request,keep i⟩
def goal : Goal := ⟨httpMax,none⟩
def disclose : Select := fun h => preserve h.content

theorem admissible {i : Nat} (le : 1025+i ≤ httpMax) :
    Accepted http goal (entry i) (sourceBytes i) (plain i) := by
  have tag : HeaderSpec (meaning i) (header i).bytes := by
    refine header_shape.mpr ⟨header i,?_,?_,rfl⟩
    · unfold httpMax at le
      simp [header,RawHeader.Valid,Descriptor.Valid,Descriptor.dictBytes,
        Descriptor.sizeBytes,Descriptor.windowBytes]
      omega
    · simp [header,meaning,RawHeader.meaning,Descriptor.sizeBytes,windowSize]
  have remainder := Nat.mod_lt i (by decide : 0 < 1024)
  obtain ⟨wireOk,_,run⟩ := blocks remainder (i/1024+1)
  have output : size (i/1024+1) (i%1024) = 1025+i := by unfold size; omega
  let z : Packet := ⟨meaning i,body (i/1024+1) (i%1024),none⟩
  rw [output] at run
  have hd : z.header.window ≤ http.maxWindow := by change 1024 ≤ httpMax; decide
  have use := FrameOutput.standard (bs := z.blocks) (h := z.header) (cs := z.checksum)
    (d := emptyDictionary) hd rfl (run []) (.inr (by rw [List.length_replicate];rfl))
    (.inl ⟨rfl,rfl⟩)
  have view : inspect http goal z = some (rise i).request := by
    obtain ⟨e,hi⟩ := geometry remainder (i/1024+1) 0
    rw [output] at e
    have dict : chooseDictionary http z.header.dictionary = some emptyDictionary := rfl
    rw [inspect,dict]
    simp only [z,Option.bind_eq_bind,Option.bind_some,Projection.scan_eq,
      show emptyDictionary.tracks = noTracks by rfl,e,hi]
    rfl
  exact .standard ⟨z,keep i,[],_,tag,rfl,(List.append_nil _).symm,rfl,
    ⟨wireOk,rfl,use⟩,view⟩

theorem collect_all {is : List Nat} (good : ∀ i ∈ is, 1025+i ≤ httpMax) :
    Collected http goal (is.map entry) (is.flatMap sourceBytes) (is.flatMap plain) ∧
      jobs disclose (is.map entry) = is.map rise := by
  induction is with
  | nil => exact ⟨.nil,rfl⟩
  | cons i is ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp good
    obtain ⟨prior,eq⟩ := ih b
    refine ⟨.cons (admissible a) prior,?_⟩
    rw [List.map_cons,List.map_cons,entry,jobs,eq]
    rfl

def input (n : Nat) := (List.range n).flatMap sourceBytes

theorem sharp {n : Nat} (positive : 0 < n) (room : n+1024 ≤ httpMax) :
    ∃ ps, prepare http goal ((List.range n).flatMap plain).length (input n) = some ps ∧
      ps.length = n ∧ (curve ps disclose).length = n+1 := by
  obtain ⟨col,js⟩ := collect_all (is := List.range n) (by
    intro i mem; have := List.mem_range.mp mem; omega)
  have ne : input n ≠ [] := by
    have cap := col.shape.1
    rw [List.length_map,List.length_range] at cap
    exact List.ne_nil_of_length_pos (Nat.lt_of_lt_of_le (by omega) cap)
  refine ⟨_,prepare_iff.mpr ⟨ne,_,col,Nat.le_refl _⟩,by simp,?_⟩
  rw [curve,List.length_map,js]
  exact attainable room

end RCompress.Zstd.Retarget.Archive.Rising
