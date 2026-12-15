import RCompress.Formats.Container.PositionTransfer

namespace RCompress.Container.Transport

variable (f : Nat → Nat)

def draft (x : Draft) := {x with start := f x.start}
def note (x : Note) := {x with offset := f x.offset}

def collected (x : Collection) : Collection :=
  ⟨bank f x.bank,x.active.map (draft f),x.notes.map (note f)⟩

def machine (m : Machine) : Machine := ⟨collected f m.collected,m.live⟩
def archive (x : Archive) : Archive :=
  ⟨x.resources.map (resource f),x.notes.map (note f)⟩

theorem export_eq (m : Machine) : (machine f m).exported = archive f m.exported := by
  simp [archive,machine,collected,bank,Machine.exported,List.map_reverse]

theorem visible (a : Archive) : (archive f a).visible = a.visible := by
  have eq (xs : List Resource) :
      ((xs.map (resource f)).filter (fun r => !r.hidden)).map Resource.plain =
      (xs.filter (fun r => !r.hidden)).map Resource.plain := by
    induction xs with
    | nil => rfl
    | cons x xs ih =>
      cases h : x.hidden <;> simp [resource,h] at ih ⊢ <;> exact ih
  exact eq _

theorem sameVolume (a : Archive) : (archive f a).volume = a.volume := by
  simp only [archive,Archive.volume,List.map_map];rfl

theorem consistency (c : Collection) : Repeats.Consistent (collected f c) ↔ Repeats.Consistent c := by
  rw [Repeats.Consistent,Repeats.Consistent]
  simp only [collected,← List.map_reverse,List.filterMap_map]
  rfl

theorem closed (m : Machine) : (machine f m).Final ↔ m.Final := by
  simp only [Machine.Final,Collection.Approved,machine,consistency]
  simp [collected]

theorem add (key : HashKey) (s : Collection) (c : Content) :
    (collected f s).add key (content f c) = (s.add key c).map (collected f) := by
  rcases c with ⟨i,⟨kind,mode⟩,bytes⟩
  simp only [Collection.add,content,header]
  cases kind.role with
  | some k => dsimp only;cases Metadata.parse k bytes <;> rfl
  | none =>
    cases kind with
    | data part flags =>
      have eq : (collected f s).active = s.active.map (draft f) := rfl
      rw [eq]
      cases part <;> cases s.active <;> simp only [Option.map_none,Option.map_some] <;>
        first | rfl | (rw [apply_ite (Option.map (collected f))];rfl)
    | _ => rfl

end RCompress.Container.Transport

namespace RCompress.Container.Transport

theorem collect (f : Nat → Nat) (key : HashKey) (s : Collection) (xs : List Content) :
    (xs.map (content f)).foldlM (Collection.add key) (collected f s) =
      (xs.foldlM (Collection.add key) s).map (collected f) := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [List.map_cons,List.foldlM_cons,List.foldlM_cons,add]
    cases s.add key x with
    | none => rfl
    | some t => exact ih t

theorem volume (f : Nat → Nat) (s : Collection) : (collected f s).volume = s.volume := by
  simp only [Collection.volume,collected,bank,List.map_map]
  cases s.active <;> rfl

theorem mass (f : Nat → Nat) (s : Collection) :
    Collection.mass (collected f s).bank.chunks = Collection.mass s.bank.chunks := by
  simp only [Collection.mass,collected,bank,List.map_map];rfl

end RCompress.Container.Transport
