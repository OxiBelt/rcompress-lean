import RCompress.Formats.Container.MaximumSavings

namespace RCompress.Container.Stream.Pressure.Small
open Wire ByteGrammar

theorem flags {part : Part} {fl : Flags} {codec : Codec} {raw : Bytes}
    (ok : Header.parser.accepts ⟨.data part fl,codec⟩ raw) : 3 ≤ raw.length := by
  obtain ⟨_,_,_,⟨_,rfl⟩,⟨_,_,_,code,sub,rfl⟩,rfl⟩ := ok
  obtain ⟨k,kind,eq⟩ := bind_pure.mp sub
  cases eq
  have extra := (Kind.valid kind).2.2
  have := (Codec.valid code).2
  rw [extra]
  simp only [Kind.extra,Flags.put,List.length_append,List.length_cons,List.length_nil]
  omega

theorem eventKind {a : Located} {e : Event} (found : event a = some e) (yes : e.starts) :
    ∃ part fl codec raw data, a.chunk.value = .content ⟨.data part fl,codec⟩ raw data := by
  unfold event at found
  cases eq : a.chunk.value with
  | content h bs xs =>
    obtain ⟨kind,codec⟩ := h
    rw [eq] at found
    cases kind <;> cases found <;> try contradiction
    exact ⟨_,_,_,_,_,rfl⟩
  | _ => rw [eq] at found;cases found <;> contradiction

variable {f : Frame} {p : Profile} {xs : Bytes} {cap : Nat}

theorem present (file : Structure p f xs) :
    ∃ a ∈ f.entries, ∃ e, a.entry = some e ∧
      4 ≤ e.head.length ∧ 3 ≤ a.chunk.payloadSize ∧ 2 ≤ extra a.chunk := by
  have count : 0 < (f.entries.filterMap event).countP Event.starts := by
    have ok := file.2.2
    generalize (f.entries.filterMap event).countP Event.starts = k at *
    generalize p.convention.footer f.flags = ext at ok
    cases ok with
    | compact => decide
    | extended h => exact h
  obtain ⟨ev,see,yes⟩ := List.countP_pos_iff.mp count
  obtain ⟨a,mem,hit⟩ := List.mem_filterMap.mp see
  obtain ⟨part,fl,codec,raw,data,eq⟩ := eventKind hit yes
  obtain ⟨_,_,_,word,_,_⟩ := file.1.spans mem
  have ⟨seq,header⟩ := Chunk.content_prefix word eq
  have low := flags header
  have one := (Varint.bound word.1).2.1
  have total := word.length
  rw [seq,List.length_append,List.length_append,Chunk.size] at total
  refine ⟨a,mem,⟨a.offset,a.chunk.lengthField++raw⟩,by rw [Located.entry,eq],?_,by omega,?_⟩
  · simp only [List.length_append];omega
  · rw [extra,eq];simp only;omega

end RCompress.Container.Stream.Pressure.Small

namespace RCompress.Container.Stream.Pressure.Small

variable {f : Frame} {p : Profile} {xs : Bytes} {cap : Nat}

theorem feasible (file : Structure p f xs) (fit : Admitted cap f.chunks) : 3 ≤ cap := by
  obtain ⟨a,mem,_,_,_,low,_⟩ := present file
  exact Nat.le_trans low (Debt.in_frame file.1 fit mem).1

theorem covering {e : Entry} {es : List Entry} (hit : e ∈ es) :
    e.head.length ≤ Debt.bytes es := by
  induction es with
  | nil => contradiction
  | cons x es ih =>
    have eq : Debt.bytes (x::es) = x.head.length+Debt.bytes es := rfl
    rcases List.mem_cons.mp hit with rfl|h
    · rw [eq];omega
    · have := ih h;rw [eq];omega

theorem directory_size (file : Structure p f xs) (fit : Admitted cap f.chunks)
    {i : Nat} (list : f.entries.filterMap Located.directory = [(i,expected f.entries)]) :
    8 ≤ cap := by
  obtain ⟨a,seen,e,ok,len,_⟩ := present file
  have mem : e ∈ (expected f.entries).entries := List.mem_filterMap.mpr ⟨_,seen,ok⟩
  have first := covering mem
  have pos := List.length_pos_iff.mpr (List.ne_nil_of_mem mem)
  have dir : (i,expected f.entries) ∈ f.entries.filterMap Located.directory := by simp [list]
  obtain ⟨d,member,hit⟩ := List.mem_filterMap.mp dir
  obtain ⟨_,_,_,word,_,_⟩ := file.1.spans member
  have upper := (Debt.in_frame file.1 fit member).1
  have lower := Debt.inside_word word hit
  omega

theorem plain {cs : List Located} (only : ∀ a ∈ cs, Located.dataOnly a) :
    cs.filterMap Located.directory = [] := by
  induction cs with
  | nil => rfl
  | cons a cs ih =>
    obtain ⟨first,more⟩ := List.forall_mem_cons.mp only
    rw [List.filterMap_cons,ih more,Located.directory]
    rw [Located.dataOnly] at first
    cases eq : a.chunk.value <;> rw [eq] at first <;> first | rfl | contradiction

theorem absent (file : Structure p f xs) (fit : Admitted cap f.chunks) (tiny : cap < 8) :
    f.entries.filterMap Located.directory = [] := by
  have closed := file.2.2
  generalize p.convention.footer f.flags = ext at closed
  generalize (f.entries.filterMap event).countP Event.starts = k at closed
  cases closed with
  | compact only => exact plain only
  | extended _ whereAt _ _ _ =>
    cases whereAt with
    | none clear => exact clear
    | one list => have := directory_size file fit list;omega

end RCompress.Container.Stream.Pressure.Small

namespace RCompress.Container.Stream.Pressure.Small

theorem footer {a : Located} {raw : Bytes} {pos : Nat} {f : Footer}
    (found : a.footer = some (pos,f)) (word : a.chunk.Word raw) :
    a.entry = none ∧ 2 ≤ extra a.chunk := by
  have same : a.chunk.value = .footer f := by
    unfold Located.footer at found
    split at found
    next eq => cases found;exact eq
    next => contradiction
  obtain ⟨_,bs,bytes,len,_⟩ := word
  rw [same] at bytes
  cases bytes with
  | footer valid =>
    have := valid.valid.2.1
    rw [List.length_cons] at len
    exact ⟨by rw [Located.entry,same],by rw [extra,same];simp only;omega⟩

theorem lastRows {cs : List Located} {p : Profile}
    (h : ending p cs = []) : cs.filterMap Located.entry = [] := by
  rw [ending] at h
  split at h
  next yes =>
    have all := List.filter_eq_nil_iff.mp h
    induction cs with
    | nil => rfl
    | cons a cs ih =>
      obtain ⟨left,right⟩ := List.forall_mem_cons.mp all
      have pad : a.isPad := by simpa using left
      have no : a.entry = none := by
        simp only [Located.isPad] at pad
        rw [Located.entry]
        cases eq : a.chunk.value <;> rw [eq] at pad <;> first | rfl | contradiction
      rw [List.filterMap_cons,no,ih (List.filter_eq_nil_iff.mpr right) right]
  next => rw [h];rfl

theorem rest {p : Profile} {pre post : List Located} {a : Located}
    (h : Last p (pre++a::post) a.offset)
    (unique : ((pre++a::post).map Located.offset).Nodup) :
    post.filterMap Located.entry = [] := by
  refine lastRows (p := p) ?_
  rw [List.map_append,List.map_cons] at unique
  have no := (List.nodup_cons.mp (List.nodup_append.mp unique).2.1).1
  rw [Last,← List.singleton_append,← List.append_assoc] at h
  have split : ending p ((pre++[a])++post) = ending p (pre++[a]) ++ ending p post := by
    unfold ending;split
    · rw [List.filter_append]
    · rfl
  rw [split,List.getLast?_append] at h
  cases seen : (ending p post).getLast? with
  | none => exact List.getLast?_eq_none_iff.mp seen
  | some b =>
    rw [seen] at h
    have eq : b.offset = a.offset := Option.some.inj h
    have mem : b ∈ ending p post := by
      obtain ⟨_,e⟩ := List.getLast?_eq_some_iff.mp seen
      simp [e]
    have inside : b ∈ post := by
      rw [ending] at mem
      split at mem
      · exact (List.mem_filter.mp mem).1
      · exact mem
    exact (no (List.mem_map.mpr ⟨_,inside,eq⟩)).elim

end RCompress.Container.Stream.Pressure.Small

namespace RCompress.Container.Stream.Pressure.Small

def Ends (cs : List Located) : Prop :=
  ∃ pre a post, cs = pre++a::post ∧ a.entry = none ∧ 2 ≤ extra a.chunk ∧
    post.filterMap Located.entry = []

theorem ended {p : Profile} {f : Frame} {xs : Bytes} (file : Structure p f xs)
    (extended : p.convention.footer f.flags) : Ends f.entries := by
  have close := file.2.2
  rw [extended] at close
  generalize (f.entries.filterMap event).countP Event.starts = k at close
  cases close with
  | @extended count ptr pos foot _ _ contains final _ =>
    have node : (pos,foot) ∈ f.entries.filterMap Located.footer := by simp [contains]
    obtain ⟨a,mem,hit⟩ := List.mem_filterMap.mp node
    obtain ⟨_,_,_,word,_,_⟩ := file.1.spans mem
    obtain ⟨left,price⟩ := footer hit word
    obtain ⟨pre,post,eq⟩ := List.mem_iff_append.mp mem
    have unique := unique_offset file.1
    rw [← (AtEnd.position hit).1,eq] at final
    rw [eq] at unique
    exact ⟨pre,a,post,eq,left,price,rest final unique⟩

end RCompress.Container.Stream.Pressure.Small
