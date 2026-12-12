import RCompress.Formats.Brotli.Resume.Release
import RCompress.Formats.Container.Codec

namespace RCompress.Container

open Brotli.Resume

/-- One uninterrupted compressed stream, possibly crossing content
    chunks. Credit is absolute across all its calls. -/
structure Channel where
  cursor : Cursor
  sent : Nat

namespace Channel

def init (ctx : Brotli.ContextTables) (src : Brotli.Sources) (ext : Bool) : Channel :=
  ⟨start ctx src ext,0⟩

def Cut (limit : Nat) (old : Channel) (input : Bytes) (count : Nat) (new : Channel)
    (out : Bytes) :=
  old.cursor.stage.demand ≤ limit ∧ Delivered limit old.cursor input new.cursor ∧
  new.sent = old.sent + count ∧ new.cursor.Portion old.sent count out

def advance (limit : Nat) (old : Channel) (input : Bytes) (count : Nat) :
    Option (Channel × Bytes) := do
  if old.cursor.stage.demand ≤ limit ∧ old.sent + count ≤ limit then
    let cursor := fastFeed old.cursor limit input
    let data ← cursor.release old.sent count
    return (⟨cursor,old.sent+count⟩,data)
  else none

variable {limit count : Nat} {s t u : Channel} {input out finalBytes : Bytes}

theorem advance_iff : advance limit s input count = some (t,out) ↔ Cut limit s input count t out := by
  constructor
  · intro got
    rw [advance] at got
    split at got
    next cap =>
      obtain ⟨_,h,e⟩ := Option.bind_eq_some_iff.mp got
      cases e
      exact ⟨cap.1,(delivered_iff cap.1).mp rfl,rfl,Cursor.release_iff.mp h⟩
    next => contradiction
  · rintro ⟨small,step,sent,part⟩
    have fit := Nat.le_trans part.demand step.2.1
    have eq := (delivered_iff small).mpr step
    simp only [advance,small,fit,and_self,↓reduceIte,eq,Cursor.release_iff.mpr part,
      Option.bind_eq_bind,Option.bind_some,Option.pure_def]
    rw [← sent]

theorem Cut.consumed (ok : Cut limit s input count t out) :
    t.cursor = s.cursor.feed limit input :=
  ((delivered_iff ok.1).mpr ok.2.1).symm.trans (fastFeed_eq ..)

theorem Cut.amount (ok : Cut limit s input count t out) :
    out.length = count ∧ t.sent ≤ limit ∧ t.cursor.stage.demand ≤ limit :=
  ⟨ok.2.2.2.length,by rw [ok.2.2.1];exact Nat.le_trans ok.2.2.2.demand ok.2.1.2.1,ok.2.1.2.1⟩

def Closed (s : Channel) := ∃ bytes, s.cursor.finish = some bytes ∧ s.sent = bytes.length

def closed (s : Channel) : Bool :=
  match s.cursor.stage with
  | .done h => decide (EndFill s.cursor.suffix ∧ s.sent = h.bytes.size)
  | _ => false

theorem closed_iff : closed s = true ↔ Closed s := by
  constructor
  · intro h
    rw [closed] at h
    split at h
    next out eq =>
      obtain ⟨endEq,size⟩ := of_decide_eq_true h
      exact ⟨_,end_iff.mpr ⟨out,_,by rw [← eq],endEq,rfl⟩,by simpa using size⟩
    next => contradiction
  · rintro ⟨bytes,done,size⟩
    obtain ⟨h,r,e,fill,rfl⟩ := end_iff.mp done
    simp [closed,e,fill,size]

/-- A compressed group represents one stream, separated by output
    counts. A keep-decoder entry inherits the preceding channel. -/
inductive Cuts (limit : Nat) : Channel → List (Bytes × Nat) → Channel → List Bytes → Prop where
  | nil (s : Channel) : Cuts limit s [] s []
  | cons {s t u a n x tail ys} :
      Cut limit s a n t x → Cuts limit t tail u ys → Cuts limit s ((a,n)::tail) u (x::ys)

variable {parts : List (Bytes × Nat)} {outputs : List Bytes}

def supplied (parts : List (Bytes × Nat)) := parts.flatMap Prod.fst

theorem Cuts.end_state (h : Cuts limit s parts t outputs) :
    t.cursor = s.cursor.feed limit (supplied parts) ∨ parts = [] ∧ t = s := by
  induction h with
  | nil => exact .inr ⟨rfl,rfl⟩
  | @cons s t u a n x tail ys cut _ ih =>
    rw [supplied,List.flatMap_cons,Cursor.feed_append,← cut.consumed]
    rcases ih with e | ⟨rfl,rfl⟩
    · exact .inl e
    · rw [List.flatMap_nil,Cursor.feed,Wire.unpack_nil,List.append_nil]
      exact .inl cut.2.1.2.2.id.symm

theorem Cuts.joined (h : Cuts limit s parts t outputs) (finished : t.Closed) :
    s.sent + outputs.flatten.length = t.sent ∧
    ∀ data, t.cursor.finish = some data → outputs.flatten = data.drop s.sent := by
  induction h with
  | nil =>
    obtain ⟨_,ok,size⟩ := finished
    refine ⟨rfl,?_⟩
    intro data e
    rw [ok] at e
    cases e
    rw [size,List.drop_length];rfl
  | @cons s t u a n x tail ys cut later ih =>
    obtain ⟨sum,rest⟩ := ih finished
    have amount := cut.amount
    have sent := cut.2.2.1
    rw [List.flatten_cons,List.length_append]
    refine ⟨by omega,?_⟩
    intro data endEq
    have whole : (t.cursor.feed limit (supplied tail)).finish = some data := by
      rcases later.end_state with state | ⟨rfl,rfl⟩
      · rwa [← state]
      · rw [supplied,List.flatMap_nil,Cursor.feed,Wire.unpack_nil,List.append_nil,cut.2.1.2.2.id]
        exact endEq
    have view := cut.2.2.2.slice amount.2.2 whole
    rw [view,rest data endEq,sent,← List.drop_drop,List.take_append_drop]

theorem Cuts.stream {ctx src ext} (h : Cuts limit (init ctx src ext) parts t outputs)
    (finished : t.Closed) : Brotli.Stream ctx src ext (supplied parts) outputs.flatten := by
  have out := h.joined finished
  obtain ⟨data,finish,_⟩ := finished
  have playback := h.end_state
  rcases playback with eq | ⟨_,rfl⟩
  · rw [eq] at finish
    rw [out.2 data (by rw [eq];exact finish)]
    exact (Brotli.Resume.decode_iff.mp finish).2
  · contradiction

end Channel
end RCompress.Container
