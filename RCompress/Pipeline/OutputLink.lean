import RCompress.Pipeline.OutputDrive
import RCompress.Cost.RawSpace

namespace RCompress.Brotli.Rolling.Quota
open LZ

def plain (c : Cursor) : Bundle := ⟨c.out,.plain []⟩

theorem plain_eq (c : Cursor) : (plain c).bytes = c.out.toList := List.append_nil _

def finish (q : Nat) (d : Delivery) : Option Delivery := do
  let x ← clip d.cursor
  return ⟨(plain x).send q 0 d.sent,x.drain⟩

def bypass (c : Cursor) (xs : Bytes) := c.suffix.isEmpty && xs.length < left c.state

def feed (k q : Nat) (d : Option Delivery) (xs : Bytes) : Option Delivery := do
  let step ← d
  if bypass step.cursor xs then
    let c ← step.cursor.interior k xs
    return ⟨(plain c).send q 0 step.sent,c.drain⟩
  else finish q (collect k q (post step.cursor xs) step.sent)

def decode (ctx : ContextTables) (src : Sources) (ext : Bool) (k q : Nat) (parts : List Bytes) :=
  finalRaw (parts.foldl (feed k q) (some ⟨#[],start ctx src ext⟩))

variable {k q : Nat} {d : Option Delivery} {observe : Bytes → Option Bytes}

theorem finish_ok {d : Delivery} {f : Resume.Cursor} (pos : 0 < q)
    (aligned : Tracks d.sent.toList d.cursor f) (safe : Raw.Safe k f)
    (joined : ∀ input, observe input = Raw.future k f input) :
    Invariant k (finish q d) observe := by
  have ok := agrees safe aligned
  rw [finish]
  cases eq : clip d.cursor with
  | none =>
    rw [eq] at ok
    exact fun input => (joined input).trans (ok input)
  | some c =>
    rw [eq] at ok
    obtain ⟨g,stored,bound,eq'⟩ := ok
    refine ⟨g,?_,bound,fun input => (joined input).trans (eq' input)⟩
    simp only [Bundle.sent _ pos,List.drop_zero,plain_eq]
    exact stored.drain

theorem feed_ok (pos : 0 < q) (ready : Invariant k d observe) (xs : Bytes) :
    Invariant k (feed k q d xs) (fun input => observe (xs++input)) := by
  cases d with
  | none => exact fun input => ready (xs++input)
  | some step =>
    obtain ⟨f,track,safe,agreement⟩ := ready
    have joined (input : Bytes) : observe (xs++input) = Raw.future k (f.feed k xs) input := by
      rw [agreement,Raw.future,Raw.future,Resume.Cursor.feed_append]
    simp only [feed,Option.bind_eq_bind,Option.bind_some]
    split
    · rw [interior_eq]
      have initial := track.receive k xs
      rw [optimized] at initial
      exact finish_ok (d := ⟨_,_⟩) pos initial (safe.next xs) joined
    · exact finish_ok pos (transfer k pos _ _ track xs) (safe.next xs) joined

theorem run (pos : 0 < q) (ready : Invariant k d observe) (parts : List Bytes) :
    finalRaw (parts.foldl (feed k q) d) = observe parts.flatten := by
  induction parts generalizing d observe with
  | nil => exact ready.final
  | cons x xs ih => exact ih (feed_ok pos ready x)

theorem exact (ctx : ContextTables) (src : Sources) (ext : Bool) (k : Nat)
    (pos : 0 < q) (parts : List Bytes) :
    decode ctx src ext k q parts = Brotli.decode ctx src ext k parts.flatten :=
  (run pos (starts ctx src ext k) parts).trans (Resume.decode_eq ..)

end RCompress.Brotli.Rolling.Quota
