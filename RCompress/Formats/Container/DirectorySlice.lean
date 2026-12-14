import RCompress.Formats.Container.DirectoryList

namespace RCompress.Container.Access

def Row.payload (r : Row) (a : Array UInt8) := slice a r.start r.count

def content (e : Located) : Option (Header × Bytes) :=
  match e.chunk.value with
  | .content h _ data => some (h,data)
  | _ => none

variable {p : Profile} {fr : Frame} {a : Array UInt8} {e : Located} {r : Row}

theorem span (wire : fr.WireWord a.toList) (mem : e ∈ fr.entries)
    (hit : actual e = some r) :
    r.offset = e.offset ∧ r.offset < r.start ∧
    r.start + r.count = e.offset + e.chunk.size ∧
    r.start + r.count ≤ a.size ∧ (r.payload a).length = r.count ∧
    content e = some (r.header,r.payload a) := by
  obtain ⟨pre,bs,tail,ok,file,off⟩ := wire.spans mem
  rw [actual] at hit
  split at hit
  next h raw data kind =>
    cases hit
    obtain ⟨eq,_⟩ := Chunk.content_prefix ok kind
    have width := ok.length
    have pos := (Wire.Varint.bound ok.1).2.1
    rw [eq,List.length_append,List.length_append] at width
    rw [eq] at file
    have len := congrArg List.length file
    simp only [Array.length_toList,List.length_append] at len
    let beginAt := e.offset+(e.chunk.lengthField.length+raw.length)
    have pull : slice a beginAt data.length = data := by
      have start : beginAt = (pre++(e.chunk.lengthField++raw)).length := by
        simp [beginAt,off]
      rw [← List.append_assoc pre,List.append_assoc _ data] at file
      rw [slice_eq,file,start,List.drop_left,List.take_left]
    simp only [Row.payload,content,kind]
    exact ⟨trivial,by omega,by omega,by omega,by rw [pull],by rw [pull]⟩
  next => contradiction

theorem all (wire : fr.WireWord a.toList) :
    (fr.entries.filterMap actual).map (fun r => (r.header,r.payload a)) =
      fr.entries.filterMap content := by
  have sub (cs : List Located) (inc : cs ⊆ fr.entries) :
      (cs.filterMap actual).map (fun r => (r.header,r.payload a)) = cs.filterMap content := by
    induction cs with
    | nil => rfl
    | cons e cs ih =>
      have rest := ih (fun _ h => inc (List.mem_cons_of_mem _ h))
      rw [List.filterMap_cons,List.filterMap_cons]
      cases hit : actual e with
      | some r =>
        have same := (span wire (inc (List.mem_cons_self ..)) hit).2.2.2.2.2
        simp [same,rest]
      | none =>
        have same : content e = none := by
          unfold content
          unfold actual at hit
          split <;> grind
        rw [same];exact rest
  exact sub fr.entries (fun _ h => h)

end RCompress.Container.Access
