import RCompress.Formats.Container.Layout
import RCompress.Formats.Container.ProfileOrder

namespace RCompress

/-- A singleton query never needs to remember two different witnesses. -/
inductive SingletonLog (α : Type) where
  | empty
  | one (x : α)
  | duplicate
  deriving Repr, BEq, DecidableEq

namespace SingletonLog

variable {α : Type}

def ofList : List α → SingletonLog α
  | [] => .empty
  | [x] => .one x
  | _ => .duplicate

def add (s : SingletonLog α) : Option α → SingletonLog α
  | none => s
  | some x => match s with
    | .empty => .one x
    | _ => .duplicate

theorem update (xs : List α) (x : Option α) :
    add (ofList xs) x = ofList (xs++x.toList) := by
  rcases xs with _|⟨_,_|⟨_,_⟩⟩ <;> cases x <;> rfl

theorem unique {xs : List α} {x : α} : ofList xs = .one x ↔ xs = [x] := by
  rcases xs with _|⟨_,_|⟨_,_⟩⟩ <;> simp [ofList]

end SingletonLog

theorem online {α σ : Type} (step : σ → α → σ) (summary : List α → σ)
    (snoc : ∀ pre x, step (summary pre) x = summary (pre++[x])) (pre xs : List α) :
    xs.foldl step (summary pre) = summary (pre++xs) := by
  induction xs generalizing pre with
  | nil => simp
  | cons x xs ih => rw [List.foldl_cons,snoc,ih];simp

end RCompress

namespace RCompress.Container.Stream

structure Ending where
  foot : SingletonLog (Nat × Footer)
  last : Option Nat
  echo : Option Nat
  deriving Repr, BEq, DecidableEq

namespace Ending

def start : Ending := ⟨.empty,none,none⟩

def step (p : Profile) (s : Ending) (x : Located) : Ending :=
  ⟨s.foot.add x.footer,
   if p.paddingAfterFooter && x.isPad then s.last else some x.offset,
   s.echo.or x.echo⟩

def summary (p : Profile) (cs : List Located) : Ending :=
  ⟨.ofList (cs.filterMap Located.footer),
   (ending p cs).getLast?.map Located.offset,
   cs.findSome? Located.echo⟩

def permits (s : Ending) (size ptr : Nat) : Bool :=
  match s.foot with
  | .one (pos,f) => decide (s.last = some pos ∧ f.Matches size ptr)
  | _ => false

end Ending
end RCompress.Container.Stream

namespace RCompress.Container.Stream.Ending

theorem last_eq (p : Profile) (cs : List Located) (x : Located) :
    (if p.paddingAfterFooter && x.isPad then (summary p cs).last else some x.offset) =
    (ending p (cs++[x])).getLast?.map Located.offset := by
  cases h : p.paddingAfterFooter <;> cases a : x.isPad <;>
    simp [summary,ending,h,a]

theorem snoc (p : Profile) (cs : List Located) (x : Located) :
    step p (summary p cs) x = summary p (cs++[x]) := by
  rw [step,last_eq]
  simp only [summary,SingletonLog.update,List.filterMap_append,List.findSome?_append]
  have e : [x].filterMap Located.footer = x.footer.toList := by
    rw [List.filterMap_cons];cases x.footer <;> rfl
  rw [e]
  cases a : x.echo <;> simp [List.findSome?,a]

theorem fold (p : Profile) (cs : List Located) :
    cs.foldl (step p) start = summary p cs := by
  have h := online _ _ (snoc p) [] cs
  rw [List.nil_append] at h
  have e : summary p [] = start := by simp [summary,ending,start,SingletonLog.ofList]
  rwa [e] at h

theorem permits_iff (p : Profile) (cs : List Located) (size ptr : Nat) :
    (summary p cs).permits size ptr ↔ ∃ pos f, cs.filterMap Located.footer = [(pos,f)] ∧
      Last p cs pos ∧ f.Matches size ptr := by
  unfold permits
  constructor
  · intro ok
    split at ok
    next pos f h =>
      exact ⟨pos,f,SingletonLog.unique.mp h,(of_decide_eq_true ok).1,(of_decide_eq_true ok).2⟩
    next => contradiction
  · rintro ⟨pos,f,h,last,eq⟩
    rw [show (summary p cs).foot = .one (pos,f) from SingletonLog.unique.mpr h]
    exact decide_eq_true ⟨last,eq⟩

end RCompress.Container.Stream.Ending

namespace RCompress.Container.Stream

inductive AtEnd where
  | absent
  | final (f : Footer)
  | invalid
  deriving BEq, DecidableEq, Repr

namespace AtEnd

def project (s : Ending) : AtEnd :=
  match s.foot with
  | .empty => .absent
  | .one (pos,f) => if s.last = some pos then .final f else .invalid
  | .duplicate => .invalid

def step (p : Profile) (t : AtEnd) (x : Located) : AtEnd :=
  match t with
  | .invalid => .invalid
  | .final f => if p.paddingAfterFooter && x.isPad then .final f else .invalid
  | .absent => match x.footer with
    | some (_,f) => .final f
    | none => .absent

def permits (t : AtEnd) (size ptr : Nat) : Bool :=
  match t with
  | .final f => decide (f.Matches size ptr)
  | _ => false

end AtEnd

structure Tail where
  foot : AtEnd
  echo : Option Nat
  deriving BEq, DecidableEq, Repr

namespace Tail

def start : Tail := ⟨.absent,none⟩
def step (p : Profile) (s : Tail) (x : Located) : Tail :=
  ⟨AtEnd.step p s.foot x,s.echo.or x.echo⟩
def project (s : Ending) : Tail := ⟨AtEnd.project s,s.echo⟩

end Tail
end RCompress.Container.Stream

namespace RCompress.Container.Stream.AtEnd

theorem position {x : Located} {pos : Nat} {f : Footer} (hit : x.footer = some (pos,f)) :
    x.offset = pos ∧ x.isPad = false := by
  unfold Located.footer at hit
  unfold Located.isPad
  cases e : x.chunk.value <;> rw [e] at hit <;> cases hit
  exact ⟨rfl,rfl⟩

theorem previous {p : Profile} {cs : List Located} {x : Located} {pos : Nat} {f : Footer}
    (unique : x.offset ∉ cs.map Located.offset)
    (h : (Ending.summary p cs).foot = .one (pos,f)) : x.offset ≠ pos := by
  have one : cs.filterMap Located.footer = [(pos,f)] := SingletonLog.unique.mp h
  obtain ⟨c,mem,hit⟩ := List.mem_filterMap.mp
    (show (pos,f) ∈ cs.filterMap Located.footer by simp [one])
  intro eq
  exact unique (List.mem_map.mpr ⟨_,mem,(position hit).1.trans eq.symm⟩)

theorem equiv (p : Profile) (x : Located) (s : Ending)
    (fresh : ∀ i f, s.foot = .one (i,f) → x.offset ≠ i) :
    step p (project s) x = project (Ending.step p s x) := by
  cases a : x.footer with
  | none =>
    cases h : s.foot with
    | empty | duplicate => simp [step,project,h,Ending.step,SingletonLog.add,a]
    | one pair =>
      obtain ⟨i,f⟩ := pair
      have ne := fresh _ _ h
      by_cases skip : p.paddingAfterFooter && x.isPad
      · by_cases last : s.last = some i <;>
          simp [step,project,h,Ending.step,SingletonLog.add,a,skip,last]
      · by_cases last : s.last = some i <;>
          simp [step,project,h,Ending.step,SingletonLog.add,a,skip,last,ne]
  | some pair =>
    obtain ⟨i,f⟩ := pair
    obtain ⟨eq,pad⟩ := position a
    cases h : s.foot with
    | empty | duplicate => simp [step,project,h,Ending.step,SingletonLog.add,a,pad,eq]
    | one pair =>
      obtain ⟨pos,v⟩ := pair
      by_cases last : s.last = some pos <;>
        simp [step,project,h,Ending.step,SingletonLog.add,a,pad,last]

theorem same (s : Ending) (size ptr : Nat) :
    (project s).permits size ptr = s.permits size ptr := by
  cases h : s.foot with
  | empty | duplicate => simp [project,permits,Ending.permits,h]
  | one pair =>
    obtain ⟨i,f⟩ := pair
    by_cases last : s.last = some i <;> simp [project,permits,Ending.permits,h,last]

end RCompress.Container.Stream.AtEnd

namespace RCompress.Container.Stream

def Unique (cs : List Located) := (cs.map Located.offset).Nodup

theorem track {σ : Type} (step : σ → Located → σ) (summary : List Located → σ)
    (snoc : ∀ (pre : List Located) (x : Located), x.offset ∉ pre.map Located.offset →
      step (summary pre) x = summary (pre++[x]))
    (pre xs : List Located) (ok : Unique (pre++xs)) :
    xs.foldl step (summary pre) = summary (pre++xs) := by
  induction xs generalizing pre with
  | nil => simp
  | cons x xs ih =>
    have fresh : x.offset ∉ pre.map Located.offset := by
      unfold Unique at ok
      rw [List.map_append,List.nodup_append] at ok
      exact fun mem => ok.2.2 _ mem x.offset (by simp) rfl
    rw [List.foldl_cons,snoc pre x fresh,ih (pre++[x]) (by simpa using ok)]
    simp

namespace Tail

def summary (p : Profile) (cs : List Located) := project (Ending.summary p cs)

theorem snoc (p : Profile) (cs : List Located) (x : Located)
    (fresh : x.offset ∉ cs.map Located.offset) :
    step p (summary p cs) x = summary p (cs++[x]) := by
  unfold summary
  rw [← Ending.snoc,step,project,AtEnd.equiv _ _ _ (fun _ _ h => AtEnd.previous fresh h)]
  rfl

theorem fold {cs : List Located} (p : Profile) (ok : Unique cs) :
    cs.foldl (step p) start = summary p cs := by
  have eq := track _ _ (snoc p) [] cs (by simpa)
  rw [List.nil_append] at eq
  have e : summary p [] = start := by
    simp [summary,project,AtEnd.project,start,Ending.summary,ending,SingletonLog.ofList]
  rwa [e] at eq

theorem frame {f : Frame} {xs : Bytes} (p : Profile) (wire : f.WireWord xs) :
    f.entries.foldl (step p) start = summary p f.entries :=
  fold p (unique_offset wire)

end Tail
end RCompress.Container.Stream

namespace RCompress.Container.Stream.Tail

theorem permits_iff (p : Profile) (cs : List Located) (size ptr : Nat) :
    (summary p cs).foot.permits size ptr ↔ ∃ pos f,
      cs.filterMap Located.footer = [(pos,f)] ∧ Last p cs pos ∧ f.Matches size ptr := by
  change (AtEnd.project _).permits _ _ = true ↔ _
  rw [AtEnd.same,Ending.permits_iff]

theorem echo_eq (p : Profile) (cs : List Located) :
    (summary p cs).echo = cs.findSome? Located.echo := rfl

/-- Without distinct offsets a physically later pad can have the
    same location as the footer. The original last-offset test then
    passes, while the streaming detector observes another byte span. -/
def ambiguous : List Located :=
  [⟨5,Chunk.make (.footer ⟨0,0⟩)⟩,⟨5,Chunk.make (.padding 0)⟩]

theorem repeated_offset : ¬ Unique ambiguous ∧
    (summary {} ambiguous).foot.permits 9 0 = true ∧
    (ambiguous.foldl (step {}) start).foot.permits 9 0 = false := by
  unfold Unique
  decide +kernel

end RCompress.Container.Stream.Tail

namespace RCompress.Container.Stream.Tail.Sweep
open Experiments.Box

def alphabet : List Piece :=
  [.footer ⟨0,0⟩,.footer ⟨1,5⟩,.padding 0,metadata (.repeated false) [],data .whole [97]]

def strings : Nat → List (List Piece)
  | 0 => [[]]
  | n+1 => (strings n).flatMap fun xs => alphabet.map (·::xs)

def reference (p : Profile) (cs : List Located) (size ptr : Nat) : Bool :=
  match cs.filterMap Located.footer with
  | [(pos,f)] => decide (Last p cs pos ∧ f.Matches size ptr)
  | _ => false

end RCompress.Container.Stream.Tail.Sweep
