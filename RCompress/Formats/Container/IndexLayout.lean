import RCompress.Formats.Container.JumpDirectory

namespace RCompress.Container.Access

def endReader (promised : Bool) (a : Array UInt8) :=
  if promised then Footer.inferEnd a else Footer.locateEnd a

def index (convention : Convention) (promised : Bool) (a : Array UInt8) :
    Option (Option Directory) := do
  let flags ← a[4]?
  if !(convention.footer flags) then return none
  let (f,_) ← endReader promised a
  if f.size = 0 ∨ f.size = a.size then seek a f.directory else none

theorem empty {cs : List Located} (only : ∀ c ∈ cs, c.dataOnly) : listed cs = none := by
  have eq : cs.filterMap Located.directory = [] := by
    induction cs with
    | nil => rfl
    | cons c cs ih =>
      obtain ⟨yes,tail⟩ := List.forall_mem_cons.mp only
      have no : c.directory = none := by
        unfold Located.dataOnly at yes
        unfold Located.directory
        split at yes <;> grind
      rw [List.filterMap_cons,no];exact ih tail
  simp [listed,eq]

variable {p : Profile} {a : Array UInt8} {fr : Frame}

theorem flag (wire : fr.WireWord a.toList) : a[4]? = some fr.flags := by
  obtain ⟨_,_,_,file⟩ := wire
  rw [← Array.getElem?_toList,file];rfl

theorem index_exact (physical : p.paddingAfterFooter = false)
    (ok : Structure p fr a.toList) (promised : Bool) :
    index p.convention promised a = some (listed fr.entries) := by
  obtain ⟨wire,_,endOk⟩ := ok
  rw [index,flag wire]
  simp only [Option.bind_eq_bind,Option.bind_some]
  generalize active : p.convention.footer fr.flags = bit at endOk ⊢
  generalize (fr.entries.filterMap event).countP Event.starts = k at endOk
  cases endOk with
  | compact only => simp [empty only]
  | @extended _ ptr pos foot _ tag footer last fit =>
    have member : (pos,foot) ∈ fr.entries.filterMap Located.footer := by simp [footer]
    obtain ⟨n,suffix,_⟩ := found wire physical last member
    have located : endReader promised a = some (foot,n) := by
      cases promised
      · exact Footer.indexed.mpr suffix
      · exact Footer.promised suffix
    have valid := fit.1
    rw [Array.length_toList] at valid
    simp only [Bool.not_true,Bool.false_eq_true,↓reduceIte,located,Option.bind_some,valid,
      fit.2,directory wire tag]

end RCompress.Container.Access
