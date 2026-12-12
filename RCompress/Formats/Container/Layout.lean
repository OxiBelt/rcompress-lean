import RCompress.Formats.Container.DirectoryCheck

namespace RCompress.Container

structure Profile where
  convention : Convention := .main
  paddingAfterFooter : Bool := false
  deriving Repr, BEq, DecidableEq, Inhabited

/-- The backwards-readable profile requires the footer to be physically
    last. An alternate profile allows trailing padding. -/
def ending (p : Profile) (cs : List Located) :=
  if p.paddingAfterFooter then cs.filter fun a => !a.isPad else cs

def Last (p : Profile) (cs : List Located) (pos : Nat) :=
  ((ending p cs).getLast?.map Located.offset) = some pos

instance (p : Profile) (cs : List Located) (pos : Nat) : Decidable (Last p cs pos) := by
  unfold Last;infer_instance

def Footer.Matches (size ptr : Nat) (f : Footer) :=
  (f.size = 0 ∨ f.size = size) ∧ f.directory = ptr

instance (size ptr : Nat) (f : Footer) : Decidable (f.Matches size ptr) := by
  unfold Footer.Matches;infer_instance

inductive Closing (p : Profile) (cs : List Located) (size : Nat) : Bool → Nat → Prop where
  | compact : (∀ c ∈ cs, c.dataOnly) → Closing p cs size false 1
  | extended {count ptr pos f} : 0 < count → DirectoryAt cs ptr →
      cs.filterMap Located.footer = [(pos,f)] → Last p cs pos → f.Matches size ptr →
      Closing p cs size true count

def closed (p : Profile) (cs : List Located) (size : Nat) (extended : Bool) (count : Nat) : Bool :=
  if extended then
    match checkDirectory cs, cs.filterMap Located.footer with
    | some ptr, [(pos,f)] =>
      decide (0 < count ∧ Last p cs pos ∧ f.Matches size ptr)
    | _,_ => false
  else decide (count = 1 ∧ ∀ c ∈ cs, c.dataOnly)

variable {profile : Profile} {cs : List Located} {size count : Nat} {extended : Bool}

theorem closed_iff :
    closed profile cs size extended count = true ↔ Closing profile cs size extended count := by
  constructor
  · intro h
    rw [closed] at h
    split at h
    next yes =>
      subst extended
      split at h
      next dir foot =>
        obtain ⟨pos,last,eq⟩ := of_decide_eq_true h
        exact .extended pos (directory_iff.mp dir) foot last eq
      next => contradiction
    next no =>
      obtain ⟨rfl,valid⟩ := of_decide_eq_true h
      rw [Bool.not_eq_true .. |>.mp no]
      exact .compact valid
  · intro h
    cases h with
    | compact only => simpa [closed] using only
    | extended pos dir foot last eq => simp [closed,directory_iff.mpr dir,foot,pos,last,eq]

def Layout (p : Profile) (flags : UInt8) (cs : List Located) (size : Nat) :=
  let events := cs.filterMap event
  ValidOrder events ∧ Closing p cs size (p.convention.footer flags) (events.countP Event.starts)

def checkLayout (p : Profile) (flags : UInt8) (cs : List Located) (size : Nat) : Bool :=
  match checkOrder cs with
  | none => false
  | some count => closed p cs size (p.convention.footer flags) count

theorem layout_iff {flags : UInt8} :
    checkLayout profile flags cs size = true ↔ Layout profile flags cs size := by
  constructor
  · intro got
    rw [checkLayout] at got
    split at got
    next => contradiction
    next order =>
      obtain ⟨valid,rfl⟩ := order_iff.mp order
      exact ⟨valid,closed_iff.mp got⟩
  · rintro ⟨valid,closing⟩
    rw [checkLayout,order_iff.mpr ⟨valid,rfl⟩]
    exact closed_iff.mpr closing

def Structure (p : Profile) (f : Frame) (xs : Bytes) :=
  f.WireWord xs ∧ Layout p f.flags f.entries xs.length

def inspect (p : Profile) (xs : Bytes) : Option Frame := do
  let f ← Frame.parse xs
  if checkLayout p f.flags f.entries xs.length then some f else none

theorem inspect_iff {f : Frame} {xs : Bytes} :
    inspect profile xs = some f ↔ Structure profile f xs := by
  constructor
  · intro h
    obtain ⟨frame,wire,sub⟩ := Option.bind_eq_some_iff.mp h
    split at sub
    next order => cases sub; exact ⟨Frame.parse_iff.mp wire,layout_iff.mp order⟩
    next => contradiction
  · rintro ⟨wire,layout⟩
    simp [inspect,Frame.parse_iff.mpr wire,layout_iff.mpr layout]

end RCompress.Container
