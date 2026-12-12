import RCompress.Formats.Container.Collect

namespace RCompress.Container.Repeats

structure Record where
  post : Bool
  fields : List MetaField
  deriving Repr, BEq

def original (n : Note) : Option Record := match n.kind with
  | .metadata => some ⟨false,n.fields⟩
  | .post => some ⟨true,n.fields⟩
  | _ => none

def echo (n : Note) : Option Record := match n.kind with
  | .repeated post => some ⟨post,n.fields⟩
  | _ => none

abbrev Label := UInt8 × UInt8
abbrev Selection := Label → Bool

/-- A global policy selects field codes. A repeated chunk may reorder
    its fields but cannot change bytes or duplicate a field occurrence. -/
def Agrees (keep : Selection) (a b : Record) :=
  a.post = b.post ∧ b.fields.Perm (a.fields.filter fun f => keep f.code)

def Valid (sources copies : List Record) :=
  copies = [] ∨ ∃ keep, Related (Agrees keep) sources copies

def selected (copies : List Record) : Selection :=
  let names := (copies.flatMap Record.fields).map MetaField.code
  fun id => names.contains id

variable {keep : Selection} {as bs : List Record} {a b : Record} {tag : Label}

theorem selected_iff : selected bs tag = true ↔
    ∃ b ∈ bs, ∃ f ∈ b.fields, f.code = tag := by
  simp only [selected,List.contains_iff_mem,List.mem_map,List.mem_flatMap]
  grind

theorem Agrees.included (ok : Agrees keep a b) {f : MetaField} (member : f ∈ b.fields) :
    f ∈ a.fields ∧ keep f.code = true := List.mem_filter.mp (ok.2.mem_iff.mp member)

theorem Agrees.required (ok : Agrees keep a b) {f : MetaField} (member : f ∈ a.fields)
    (chosen : keep f.code = true) : f ∈ b.fields :=
  ok.2.mem_iff.mpr (List.mem_filter.mpr ⟨member,chosen⟩)

theorem smallest (ok : Related (Agrees keep) as bs) (present : selected bs tag = true) :
    keep tag = true := by
  obtain ⟨b,m,f,inCopy,rfl⟩ := selected_iff.mp present
  obtain ⟨_,_,both⟩ := ok.at_right m
  exact (both.included inCopy).2

theorem infer_policy (ok : Related (Agrees keep) as bs) :
    Related (Agrees (selected bs)) as bs := by
  have lift {xs ys : List Record} (rel : Related (Agrees keep) xs ys)
      (subset : ys ⊆ bs) : Related (Agrees (selected bs)) xs ys := by
    induction rel with
    | nil => exact .nil
    | @cons a b xs ys first rest ih =>
      refine .cons ⟨first.1,?_⟩ (ih (fun y h => subset (List.mem_cons_of_mem _ h)))
      have congr : ∀ f ∈ a.fields, keep f.code = selected bs f.code := by
        intro f mem
        apply Bool.eq_iff_iff.mpr
        constructor
        · intro chosen
          exact selected_iff.mpr ⟨b,subset List.mem_cons_self,f,first.required mem chosen,rfl⟩
        · exact smallest ok
      have eq : a.fields.filter (fun f => keep f.code) =
          a.fields.filter (fun f => selected bs f.code) := List.filter_congr congr
      rw [← eq]
      exact first.2
  exact lift ok (fun _ h => h)

def checkPairs (keep : Selection) : List Record → List Record → Bool
  | [],[] => true
  | a::as,b::bs =>
    (a.post == b.post) && b.fields.isPerm (a.fields.filter fun f => keep f.code) &&
      checkPairs keep as bs
  | _,_ => false

theorem checkPairs_iff : checkPairs keep as bs = true ↔ Related (Agrees keep) as bs := by
  constructor
  · intro h
    induction as generalizing bs with
    | nil => cases bs with
      | nil => exact .nil
      | cons => contradiction
    | cons a as ih =>
      cases bs with
      | nil => contradiction
      | cons b bs =>
        rw [checkPairs,Bool.and_eq_true,Bool.and_eq_true,beq_iff_eq,List.isPerm_iff] at h
        exact .cons h.1 (ih h.2)
  · intro rel
    induction rel with
    | nil => rfl
    | cons both _ ih =>
      rw [checkPairs,Bool.and_eq_true,Bool.and_eq_true,beq_iff_eq,List.isPerm_iff]
      exact ⟨both,ih⟩

def check (sources copies : List Record) :=
  copies.isEmpty || checkPairs (selected copies) sources copies

theorem check_iff : check as bs = true ↔ Valid as bs := by
  rw [check,Bool.or_eq_true,List.isEmpty_iff,checkPairs_iff,Valid]
  constructor
  · exact fun h => h.imp_right fun rel => ⟨_,rel⟩
  · exact fun h => h.imp_right fun ⟨_,rel⟩ => infer_policy rel

theorem all_or_none (valid : Valid as bs) : bs = [] ∨ as.length = bs.length := by
  rcases valid with empty | ⟨_,ok⟩
  · exact .inl empty
  · exact .inr ok.length

def Consistent (s : Collection) :=
  let entries := s.notes.reverse
  Valid (entries.filterMap original) (entries.filterMap echo)

def consistent (s : Collection) :=
  let entries := s.notes.reverse
  check (entries.filterMap original) (entries.filterMap echo)

theorem consistent_iff (s : Collection) : consistent s = true ↔ Consistent s := check_iff

end RCompress.Container.Repeats
