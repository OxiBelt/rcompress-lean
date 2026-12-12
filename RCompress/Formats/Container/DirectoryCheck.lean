import RCompress.Formats.Container.Ordering

namespace RCompress.Container

namespace Located

def entry (a : Located) : Option Entry :=
  match a.chunk.value with
  | .content _ raw _ => some ⟨a.offset,a.chunk.lengthField ++ raw⟩
  | _ => none

def directory (a : Located) : Option (Nat × Directory) :=
  match a.chunk.value with
  | .directory d => some (a.offset,d)
  | _ => none

def footer (a : Located) : Option (Nat × Footer) :=
  match a.chunk.value with
  | .footer f => some (a.offset,f)
  | _ => none

def isPad (a : Located) :=
  match a.chunk.value with
  | .padding _ => true
  | _ => false

def echo (a : Located) : Option Nat :=
  match a.chunk.value with
  | .content ⟨.repeated _,_⟩ _ _ => some a.offset
  | _ => none

def dataOnly (a : Located) := match a.chunk.value with
  | .padding _ | .content ⟨.data ..,_⟩ _ _ => True
  | _ => False

instance (a : Located) : Decidable a.dataOnly := by
  unfold dataOnly;split <;> infer_instance

end Located

def expected (cs : List Located) : Directory :=
  ⟨(cs.findSome? Located.echo).getD 0,cs.filterMap Located.entry⟩

inductive DirectoryAt (cs : List Located) : Nat → Prop where
  | none : cs.filterMap Located.directory = [] → cs.findSome? Located.echo = none →
      DirectoryAt cs 0
  | one {p : Nat} : cs.filterMap Located.directory = [(p,expected cs)] → DirectoryAt cs p

def checkDirectory (cs : List Located) : Option Nat :=
  match cs.filterMap Located.directory with
  | [] => if (cs.findSome? Located.echo).isNone then some 0 else none
  | [(ptr,d)] => if d = expected cs then some ptr else none
  | _ => none

variable {cs : List Located} {p : Nat}

theorem directory_iff : checkDirectory cs = some p ↔ DirectoryAt cs p := by
  constructor
  · intro got
    rw [checkDirectory] at got
    split at got
    next empty =>
      split at got
      next no => cases got;exact .none empty (Option.isNone_iff_eq_none.mp no)
      next => contradiction
    next ptr d hit =>
      split at got
      next ok =>
        cases got
        rw [ok] at hit
        exact .one hit
      next => contradiction
    next => contradiction
  · intro valid
    cases valid with
    | none noDir noRepeat => simp [checkDirectory,noDir,noRepeat]
    | one eq => simp [checkDirectory,eq]

theorem entry_corresponds {f : Frame} {xs : Bytes} (wire : f.WireWord xs)
    {e : Entry} (h : e ∈ (expected f.entries).entries) :
    ∃ pre post payload head raw lengthField,
      e.ptr = pre.length ∧ e.head = lengthField ++ raw ∧ Header.parser.accepts head raw ∧
      Wire.Varint.field.accepts (raw.length+payload.length) lengthField ∧
      xs = pre ++ (e.head ++ payload) ++ post := by
  obtain ⟨v,mem,result⟩ := List.mem_filterMap.mp h
  obtain ⟨pre,b,post,chunk,eq,off⟩ := wire.spans mem
  unfold Located.entry at result
  split at result
  next head raw payload kind =>
    cases result
    obtain ⟨bytes,valid⟩ := Chunk.content_prefix chunk kind
    have len := chunk.length
    rw [bytes,List.length_append,List.length_append,Chunk.size] at len
    exact ⟨pre,post,payload,head,raw,_,off,rfl,valid,
      by rw [show raw.length + payload.length = v.chunk.payloadSize by omega];exact chunk.1,
      by rw [eq,bytes]⟩
  next => contradiction

theorem all_listed {a : Located} (mem : a ∈ cs) {h : Header} {raw payload : Bytes}
    (content : a.chunk.value = .content h raw payload) :
    Entry.mk a.offset (a.chunk.lengthField ++ raw) ∈ (expected cs).entries :=
  List.mem_filterMap.mpr ⟨a,mem,by simp [Located.entry,content]⟩

theorem unique_offset {f : Frame} {xs : Bytes} (wire : f.WireWord xs) :
    (f.entries.map Located.offset).Nodup := by
  rw [List.Nodup,List.pairwise_map]
  apply List.Pairwise.imp_of_mem _ wire.ordered
  intro a b mem _ ab
  have := (wire.spans mem)
  obtain ⟨_,_,_,h,_,_⟩ := this
  have := h.bounds.2.1
  omega

end RCompress.Container
