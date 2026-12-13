import RCompress.Pipeline.RawCheckpoint

namespace RCompress.Brotli.Rolling
open Wire

def Cursor.chunk (c : Cursor) (k : Nat) (xs : Bytes) := clip (c.feed k xs)

def advanceRaw (k : Nat) (d : Option Delivery) (xs : Bytes) : Option Delivery := do
  let prior ← d
  let next ← prior.cursor.chunk k xs
  return ⟨prior.sent ++ next.out,next.drain⟩

def finalRaw (d : Option Delivery) := d.bind Delivery.final

def streamed (ctx : ContextTables) (src : Sources) (ext : Bool) (limit : Nat) (parts : List Bytes) :=
  finalRaw (parts.foldl (advanceRaw limit) (some ⟨#[],start ctx src ext⟩))

def Invariant (k : Nat) (d : Option Delivery) (observe : Bytes → Option Bytes) :=
  match d with
  | none => ∀ input, observe input = none
  | some stage => ∃ f, Tracks stage.sent.toList stage.cursor f ∧ Raw.Safe k f ∧
      ∀ input, observe input = Raw.future k f input

variable {k : Nat} {d : Option Delivery} {observe : Bytes → Option Bytes}

theorem Invariant.extend (ready : Invariant k d observe) (xs : Bytes) :
    Invariant k (advanceRaw k d xs) (fun input => observe (xs++input)) := by
  cases d with
  | none => exact fun input => ready (xs++input)
  | some s =>
    obtain ⟨f,track,safe,agreement⟩ := ready
    have aligned := track.receive k xs
    rw [optimized] at aligned
    have ok := agrees (safe.next xs) aligned
    have joined (input : Bytes) : observe (xs++input) = Raw.future k (f.feed k xs) input := by
      rw [agreement,Raw.future,Raw.future,Resume.Cursor.feed_append]
    simp only [advanceRaw,Cursor.chunk,Option.bind_eq_bind,Option.bind_some]
    cases eq : clip (s.cursor.feed k xs) with
    | none =>
      rw [eq] at ok
      exact fun input => (joined input).trans (ok input)
    | some c =>
      rw [eq] at ok
      obtain ⟨g,stored,bound,eq'⟩ := ok
      refine ⟨g,?_,bound,fun input => (joined input).trans (eq' input)⟩
      simp only [Array.toList_append];exact stored.drain

theorem Invariant.final (ready : Invariant k d observe) :
    finalRaw d = observe [] := by
  cases d with
  | none => exact (ready []).symm
  | some stage =>
    obtain ⟨f,ok,safe,eq⟩ := ready
    rw [eq,safe.none]
    exact ok.finish

theorem Invariant.run (ready : Invariant k d observe) (parts : List Bytes) :
    finalRaw (parts.foldl (advanceRaw k) d) = observe parts.flatten := by
  induction parts generalizing d observe with
  | nil => exact ready.final
  | cons x xs ih => exact ih (ready.extend x)

theorem starts (ctx : ContextTables) (src : Sources) (ext : Bool) (k : Nat) :
    Invariant k (some ⟨#[],start ctx src ext⟩) (Resume.decode ctx src ext k) :=
  ⟨_,begin_ok ctx src ext k,⟨(Resume.pump_safe k (.start ctx src ext) [] (Nat.zero_le k)).1,
    Resume.pump_settled k (.start ctx src ext) []⟩,fun input => by
      rw [Raw.future,← Resume.Cursor.feed_append,List.nil_append];rfl⟩

theorem streamed_eq (ctx : ContextTables) (src : Sources) (ext : Bool) (k : Nat)
    (parts : List Bytes) :
    streamed ctx src ext k parts = decode ctx src ext k parts.flatten :=
  ((starts ctx src ext k).run parts).trans (Resume.decode_eq ..)

end RCompress.Brotli.Rolling
