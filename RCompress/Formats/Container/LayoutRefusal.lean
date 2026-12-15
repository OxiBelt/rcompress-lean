import RCompress.Formats.Container.PacketLayout

namespace RCompress.Container.Stream.LayoutState
open ProfileOrder

def failed (d : Debt) := match d with | .mismatch => true | _ => false

def dead : LayoutState → Bool
  | .compact c => c == 0
  | .extended c t d =>
    c == 0 || (match t.foot with | .invalid => true | _ => false) ||
      failed d

theorem terminal (size : Nat) (z : LayoutState) (h : dead z) : accept size z = false := by
  cases z with
  | compact c =>
    rw [dead,beq_iff_eq] at h
    subst c;rfl
  | extended c t d =>
    rw [dead,Bool.or_eq_true,Bool.or_eq_true,beq_iff_eq] at h
    rcases h with (rfl|bad)|bad
    · rfl
    · cases h : t.foot <;> rw [h] at bad <;> try contradiction
      rw [accept,validEnd,h]
      cases d.check t.echo <;> simp [AtEnd.permits]
    · cases d <;> cases bad
      exact Bool.and_false _

theorem zero (ext : Bool) (x : Located) : locateStep ext 0 x = 0 := by
  rw [locateStep]
  cases event x with
  | none => rfl
  | some e => cases ext <;> rfl

theorem irreversible (p : Profile) (z : LayoutState) (a : Located)
    (h : dead z) : dead (step p z a) := by
  cases z with
  | compact c =>
    rw [dead,beq_iff_eq] at h
    subst c;rw [step,zero];rfl
  | extended c t d =>
    rw [dead,Bool.or_eq_true,Bool.or_eq_true,beq_iff_eq] at h
    rw [step,dead,Bool.or_eq_true,Bool.or_eq_true,beq_iff_eq]
    rcases h with (rfl|bad)|bad
    · exact .inl (.inl (zero _ _))
    · left;right
      cases eq : t.foot <;> rw [eq] at bad <;> try contradiction
      rw [Tail.step,eq];rfl
    · right
      cases d <;> try contradiction
      rw [show Debt.step .mismatch a = .mismatch from Debt.absorbing [a]];rfl

end RCompress.Container.Stream.LayoutState

namespace RCompress.Container.Stream.LayoutState

def attempt (p : Profile) (z : LayoutState) (a : Located) :=
  let t := step p z a
  if dead t then none else some t

theorem final_reject (p : Profile) (z : LayoutState) (as : List Located)
    (bad : dead z) : dead (as.foldl (step p) z) := by
  induction as generalizing z with
  | nil => exact bad
  | cons x xs ih => exact ih _ (irreversible p _ _ bad)

theorem reached (p : Profile) (z : LayoutState) (xs : List Located)
    (size : Nat) (ok : accept size (xs.foldl (step p) z)) :
    xs.foldlM (attempt p) z = some (xs.foldl (step p) z) := by
  induction xs generalizing z with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons] at ok ⊢
    have good : ¬dead (step p z x) := fun no =>
      Bool.false_ne_true ((terminal _ _ (final_reject p _ xs no)).symm.trans ok)
    simp only [List.foldlM_cons,attempt,ite_eq_right good,Option.bind_eq_bind,Option.bind_some]
    exact ih _ ok

theorem passed (p : Profile) (z : LayoutState) (xs : List Located) {t : LayoutState}
    (ok : xs.foldlM (attempt p) z = some t) :
    t = xs.foldl (step p) z := by
  induction xs generalizing z with
  | nil => cases ok;rfl
  | cons x xs ih =>
    rw [List.foldlM_cons,attempt] at ok
    split at ok
    · contradiction
    · exact ih _ ok

end RCompress.Container.Stream.LayoutState

namespace RCompress.Container.Stream.LayoutState

def early (p : Profile) : Sink LayoutState Unit :=
  {validator p with push := attempt p}

theorem transfer (p : Profile) (f : Frame) :
    (early p).process f = (validator p).process f := by
  let z := start p f.flags
  let stop := (validator p).close f.size
  change (f.entries.foldlM (attempt p) z).bind stop =
    (f.entries.foldlM (validator p).push z).bind stop
  rw [folded]
  cases h : f.entries.foldlM (attempt p) z with
  | some a => rw [passed _ _ _ h]
  | none =>
    have no : ¬accept f.size (f.entries.foldl (step p) z) := by
      intro ok
      rw [reached _ _ _ _ ok] at h
      contradiction
    change none = if accept f.size (f.entries.foldl (step p) z) then some () else none
    rw [ite_eq_right no]

theorem exact (p : Profile) (parts : List Bytes) :
    (early p).packets full parts = (inspect p parts.flatten).map (fun _ => ()) := by
  rw [← inspect_eq,Sink.run,Sink.run,funext (transfer p)]

theorem future (p : Profile) (flags : UInt8) (pre post : List Located)
    (ok : Unique (pre++post)) (size : Nat) (bad : dead (result p flags pre)) :
    ¬ Layout p flags (pre++post) size := by
  unfold result at bad
  rw [← layout_iff,← agreement p _ _ ok,result,List.foldl_append,
    terminal _ _ (final_reject p _ post bad)]
  decide

end RCompress.Container.Stream.LayoutState
