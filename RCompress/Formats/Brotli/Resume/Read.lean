import RCompress.Formats.Brotli.Resume.Language

namespace RCompress.Brotli.Resume
open Wire

def readBody (e : Environment) (h : History) (last : Bool) (c : Coding)
    (s : Categories) (k : Nat) (bs : Bits) : Option (Stage × Bits) := do
  if k = 0 then
    if s.covered then some (after e h last,bs) else none
  else
    let (op,r) ← (plan e c s h k).run bs
    if op.sized then
      let frame := handoff h.bytes.size (issue e) h k op
      let next ← frame.2
      return (.body e next last c op.categories (k-(next.bytes.size-frame.1)),r)
    else none

def readAt (pos : Nat) (s : Stage) (bs : Bits) : Option (Stage × Bits) :=
  match s with
  | .start ctx src ext =>
    ((window ext).run bs).map fun (w,r) => (.head (environment ctx src w) {},r)
  | .head e h =>
    (header.run bs).map fun (hd,r) => (.payload e h hd.last hd.kind,r)
  | .payload e h last .done => some (after e h last,bs)
  | .payload e h last (.metadata n) =>
    ((alignedLiteral pos n).run bs).map fun (_,r) => (after e h last,r)
  | .payload e h last (.raw n) =>
    ((alignedLiteral pos n).run bs).map fun (raw,r) => (after e (h.put raw) last,r)
  | .payload e h last (.coded n) =>
    ((coding e.large).run bs).map fun ((s,c),r) => (.body e h last c s n,r)
  | .body e h last c cats k => readBody e h last c cats k bs
  | .done _ => none

variable {pos : Nat} {s t : Stage} {bs a r : Bits}

theorem readAt_sound (ok : readAt pos s bs = some (t,r)) :
    ∃ front, Step pos s t front ∧ bs = front ++ r := by
  cases s with
  | start =>
    obtain ⟨⟨_,_⟩,w,eq⟩ := Option.map_eq_some_iff.mp ok
    cases eq
    obtain ⟨_,spec,rfl⟩ := (Grammar.run_iff ..).mp w
    exact ⟨_,.init spec,rfl⟩
  | head =>
    obtain ⟨⟨_,_⟩,hd,eq⟩ := Option.map_eq_some_iff.mp ok
    cases eq
    obtain ⟨_,spec,rfl⟩ := (Grammar.run_iff ..).mp hd
    exact ⟨_,.head spec,rfl⟩
  | payload e h last kind =>
    cases kind with
    | done => cases ok;exact ⟨_,.empty,rfl⟩
    | raw =>
      obtain ⟨⟨_,_⟩,stored,eq⟩ := Option.map_eq_some_iff.mp ok
      cases eq
      obtain ⟨_,spec,rfl⟩ := (Grammar.run_iff ..).mp stored
      exact ⟨_,.raw spec,rfl⟩
    | metadata =>
      obtain ⟨⟨_,_⟩,metaData,eq⟩ := Option.map_eq_some_iff.mp ok
      cases eq
      obtain ⟨_,spec,rfl⟩ := (Grammar.run_iff ..).mp metaData
      exact ⟨_,.skip spec,rfl⟩
    | coded =>
      obtain ⟨⟨⟨_,_⟩,_⟩,books,eq⟩ := Option.map_eq_some_iff.mp ok
      cases eq
      obtain ⟨_,spec,rfl⟩ := (Grammar.run_iff ..).mp books
      exact ⟨_,.codes spec,rfl⟩
  | body e h last c cats k =>
    rw [readAt,readBody] at ok
    split at ok
    next zero =>
      subst k
      split at ok
      next ending => cases ok; exact ⟨_,.close ending,rfl⟩
      next => contradiction
    next nonzero =>
      obtain ⟨⟨op,suf⟩,parsed,more⟩ := Option.bind_eq_some_iff.mp ok
      dsimp only at more
      split at more
      next legal =>
        obtain ⟨next,got,eq⟩ := Option.bind_eq_some_iff.mp more
        cases eq
        obtain ⟨action,cap⟩ := (issue_iff (insertion_gate parsed).1).mp got
        obtain ⟨_,cmd,rfl⟩ := (Grammar.run_iff ..).mp parsed
        exact ⟨_,.issue (by omega) cmd legal action cap,rfl⟩
      next => contradiction
  | done => contradiction

theorem Step.read (spec : Step pos s t a) (r : Bits) :
    readAt pos s (a ++ r) = some (t,r) := by
  cases spec with
  | init x | head x | raw x | skip x | codes x =>
    simp only [readAt,Grammar.run_append _ x,Option.map_some]
  | empty => rfl
  | close ok => simp [readAt,readBody,ok]
  | issue pos cmd legal action bound =>
    have first := Grammar.run_append _ cmd r
    have applied := (issue_iff (insertion_gate first).1).mpr ⟨action,bound⟩
    simp only [readAt,readBody,Nat.ne_of_gt pos,↓reduceIte,first,Option.bind_eq_bind,
      Option.bind_some,legal,handoff,applied,Option.pure_def]

theorem readAt_iff : readAt pos s bs = some (t,r) ↔
    ∃ front, Step pos s t front ∧ bs = front ++ r := by
  constructor
  · exact readAt_sound
  · rintro ⟨_,ok,rfl⟩;exact ok.read _

/-- Only alignment-sensitive fields consult the buffered suffix size.
    A byte boundary at the end of the buffer determines the phase. -/
def read (s : Stage) (bs : Bits) :=
  match s with
  | .payload _ _ _ (.raw _) | .payload _ _ _ (.metadata _) =>
    readAt (8-bs.length%8) s bs
  | _ => readAt 0 s bs

theorem read_eq (s : Stage) (aligned : (pos+bs.length)%8 = 0) :
    read s bs = readAt pos s bs := by
  cases s with
  | payload e h last kind =>
    have eq : padding (8-bs.length%8) = padding pos := by unfold padding;omega
    cases kind with
    | raw | metadata => simp only [read,readAt,alignedLiteral,eq]
    | _ => rfl
  | _ => rfl

theorem read_iff (aligned : (pos+bs.length)%8 = 0) :
    read s bs = some (t,r) ↔ ∃ front, Step pos s t front ∧ bs = front ++ r := by
  rw [read_eq s aligned,readAt_iff]

end RCompress.Brotli.Resume
