import RCompress.Formats.Container.Execute

namespace RCompress.Container

structure Archive where
  resources : List Resource
  notes : List Note
  deriving Repr, BEq

def Archive.visible (a : Archive) :=
  (a.resources.filter fun r => !r.hidden).map Resource.plain

def Archive.volume (a : Archive) :=
  (a.resources.map fun r => r.plain.length).sum

def Machine.exported (s : Machine) : Archive :=
  ⟨s.collected.bank.resources.reverse,s.collected.notes.reverse⟩

def Represents (p : Policy) (s : Brotli.Standard) (limit : Nat) (input : Bytes) (a : Archive) :=
  ∃ frame finalState left, Structure p.profile frame input ∧
    Run p s {} limit frame.entries finalState left ∧ finalState.Final ∧
    finalState.exported = a

/-- Extraction returns a value only after the final channel, resource,
    directory and repeat-series checks. Names stay in memory as data. -/
def extract (p : Policy) (s : Brotli.Standard) (limit : Nat) (input : Bytes) : Option Archive := do
  let frame ← inspect p.profile input
  let (result,_) ← execute p s {} limit frame.entries
  if result.finished then some result.exported else none

def unpack (p : Policy) (s : Brotli.Standard) (limit : Nat) (input : Bytes) :=
  (extract p s limit input).map Archive.visible

variable {p : Policy} {s : Brotli.Standard} {k : Nat} {xs : Bytes} {a : Archive}

theorem extract_iff : extract p s k xs = some a ↔ Represents p s k xs a := by
  constructor
  · intro got
    obtain ⟨f,h,sub⟩ := Option.bind_eq_some_iff.mp got
    obtain ⟨⟨_,_⟩,exec,done⟩ := Option.bind_eq_some_iff.mp sub
    dsimp only at done
    split at done
    next approved =>
      cases done
      exact ⟨_,_,_,inspect_iff.mp h,execute_iff.mp exec,Machine.finished_iff.mp approved,rfl⟩
    next => contradiction
  · rintro ⟨_,_,_,wire,run,ending,rfl⟩
    simp [extract,inspect_iff.mpr wire,execute_iff.mpr run,Machine.finished_iff.mpr ending]

theorem Represents.unique {b : Archive} (one : Represents p s k xs a) (two : Represents p s k xs b) :
    a = b := Option.some.inj ((extract_iff.mpr one).symm.trans (extract_iff.mpr two))

theorem Represents.limit (h : Represents p s k xs a) :
    a.volume ≤ k ∧ a.visible.flatten.length ≤ k := by
  obtain ⟨_,finalState,_,_,run,_,rfl⟩ := h
  have used := run.cost.2.1
  have init : ({} : Machine).collected.volume = 0 := rfl
  rw [init,Nat.zero_add] at used
  have cap : finalState.collected.volume ≤ k := by omega
  refine ⟨?_,Nat.le_trans finalState.collected.visible_length cap⟩
  simp only [Machine.exported,Archive.volume,List.map_reverse,List.sum_reverse]
  exact Nat.le_trans (Nat.le_add_right ..) cap

theorem unpack_iff {visible : List Bytes} :
    unpack p s k xs = some visible ↔ ∃ a, Represents p s k xs a ∧ a.visible = visible := by
  simp only [unpack,Option.map_eq_some_iff,extract_iff]

theorem output_limit {visible : List Bytes} (ok : unpack p s k xs = some visible) :
    visible.flatten.length ≤ k := by
  obtain ⟨a,valid,rfl⟩ := unpack_iff.mp ok
  exact valid.limit.2

end RCompress.Container
