import RCompress.Formats.Container.FrameFeed
import RCompress.Formats.Container.ProfileOrder
import RCompress.Formats.Container.FooterCarry
import RCompress.Formats.Container.DirectoryDebt
import RCompress.Formats.Container.PlacedFrame

namespace RCompress.Container.Stream

inductive LayoutState where
  | compact (control : ProfileOrder.Code false)
  | extended (control : ProfileOrder.Code true) (tail : Tail) (debt : Debt)
  deriving Repr, BEq, DecidableEq

namespace LayoutState
open ProfileOrder

def start (p : Profile) (flags : UInt8) : LayoutState :=
  if p.convention.footer flags then .extended (initial true) Tail.start Debt.start
  else .compact (initial false)

def step (p : Profile) (z : LayoutState) (a : Located) : LayoutState :=
  match z with
  | .compact k => .compact (locateStep false k a)
  | .extended k tail debt =>
    .extended (locateStep true k a) (Tail.step p tail a) (Debt.step debt a)

def validEnd (tail : Tail) (debt : Debt) (size : Nat) :=
  (debt.check tail.echo).any (fun ptr => tail.foot.permits size ptr)

def accept (size : Nat) : LayoutState → Bool
  | .compact k => close false k
  | .extended k tail debt => close true k && validEnd tail debt size

def result (p : Profile) (flags : UInt8) (cs : List Located) :=
  cs.foldl (step p) (start p flags)

theorem compact_fold (p : Profile) (k : Code false) (cs : List Located) :
    cs.foldl (step p) (.compact k) = .compact (cs.foldl (locateStep false) k) := by
  induction cs generalizing k with
  | nil => rfl
  | cons a cs ih => exact ih _

theorem extended_fold (p : Profile) (k : Code true) (t : Tail) (d : Debt) (cs : List Located) :
    cs.foldl (step p) (.extended k t d) =
    .extended (cs.foldl (locateStep true) k) (cs.foldl (Tail.step p) t)
      (cs.foldl Debt.step d) := by
  induction cs generalizing k t d with
  | nil => rfl
  | cons a cs ih => exact ih _ _ _

end LayoutState
end RCompress.Container.Stream

namespace RCompress.Container.Stream.LayoutState
open ProfileOrder

theorem small (p : Profile) (cs : List Located) (size count : Nat) :
    Closing p cs size false count ↔ count = 1 ∧ ∀ c ∈ cs, c.dataOnly := by
  constructor
  · intro h
    cases h with
    | compact rows => exact ⟨rfl,rows⟩
  · rintro ⟨rfl,rows⟩
    exact .compact rows

theorem large (p : Profile) (cs : List Located) (size count : Nat) :
    Closing p cs size true count ↔ 0 < count ∧
      validEnd (Tail.summary p cs) (Debt.summary cs) size := by
  simp only [validEnd,Tail.echo_eq,Debt.check_eq,Option.any_eq_true,directory_iff,
    Tail.permits_iff]
  constructor
  · intro h
    cases h with
    | extended pos dir singleton last eq =>
      exact ⟨pos,_,dir,_,_,singleton,last,eq⟩
  · rintro ⟨counted,ptr,dir,i,f,h,final,eq⟩
    exact .extended counted dir h final eq

theorem agreement (p : Profile) (flags : UInt8) (cs : List Located)
    (unique : Unique cs) (size : Nat) :
    accept size (result p flags cs) = checkLayout p flags cs size := by
  apply Bool.eq_iff_iff.mpr
  rw [layout_iff,Layout,result,start]
  cases flag : p.convention.footer flags with
  | false =>
    simp only [Bool.false_eq_true,↓reduceIte,compact_fold,accept,exact_code,
      small,Need,picked,decide_eq_true_eq,data_only]
    simp
  | true =>
    simp only [↓reduceIte,extended_fold,accept,Tail.fold p unique,Debt.fold,
      Bool.and_eq_true,exact_code,large,Need,picked,decide_eq_true_eq]
    simp [and_assoc]

end RCompress.Container.Stream.LayoutState

namespace RCompress.Container.Stream.LayoutState

def validator (p : Profile) : Sink LayoutState Unit where
  beginFrame b := some (start p b)
  push s a := some (step p s a)
  close size z := if accept size z then some () else none

theorem folded (p : Profile) (cs : List Located) (z : LayoutState) :
    cs.foldlM (validator p).push z = some (cs.foldl (step p) z) := by
  induction cs generalizing z with
  | nil => rfl
  | cons a cs ih => exact ih _

theorem check_frame (p : Profile) {f : Frame} {xs : Bytes} (raw : f.WireWord xs) :
    (validator p).process f = if checkLayout p f.flags f.entries xs.length then some () else none := by
  rw [Sink.process]
  change ((f.entries.foldlM (validator p).push (start p f.flags)).bind
    fun z => (validator p).close f.size z) = _
  rw [folded,Option.bind_some,raw.size_eq,← agreement p _ _ (unique_offset raw) xs.length]
  rfl

theorem inspect_eq (p : Profile) (parts : List Bytes) :
    (validator p).packets full parts = (inspect p parts.flatten).map (fun _ => ()) := by
  rw [Sink.run,inspect]
  cases h : Frame.parse parts.flatten with
  | none => rfl
  | some f =>
    rw [Option.bind_some,check_frame p (Frame.parse_iff.mp h)]
    simp only [Option.bind_eq_bind,Option.bind_some]
    cases checkLayout p f.flags f.entries parts.flatten.length <;> rfl

end RCompress.Container.Stream.LayoutState

namespace RCompress.Container.Stream.LayoutTests
open Experiments.Box

def files (p : Profile) : List (String × Bytes) :=
  let compact := Frame.put (p.convention.encode false)
  let large := Frame.put (p.convention.encode true)
  let item := data .whole [4,8,0]
  let forward : Placement.Split := ⟨[.padding 112],[item,data .whole []]⟩
  let middle : Placement.Split := ⟨[item],[data .whole [42]]⟩
  [("compact",compact [item]),
   ("fragment",compact [data .first [4],.padding 0,data .middle [8],data .last [0]]),
   ("two",compact [item,item]),
   ("indexed",Builder.emit p [item,data .whole [7]]),
   ("earlier",(forward.emit p).getD []),
   ("interior",(middle.emit p).getD []),
   ("no-index",large [item,.footer ⟨0,0⟩]),
   ("padding",large [item,.footer ⟨0,0⟩,.padding 0]),
   ("echo",Builder.emit p [metadata .metadata [],item,metadata (.repeated false) []]),
   ("duplicate",large [item,.footer ⟨0,0⟩,.footer ⟨0,0⟩]),
   ("orphan",large [item,metadata (.repeated false) [],.footer ⟨0,0⟩]),
   ("truncated",compact [item]++[0x80])]

def conforms (p : Profile) (xs : Bytes) (packets : List Bytes) : Bool :=
  let got := (LayoutState.validator p).packets full packets
  got == (inspect p xs).map fun _ => ()

end RCompress.Container.Stream.LayoutTests
