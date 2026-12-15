import RCompress.Formats.Container.ResourceTransfer
import RCompress.Experiments.Archive
import RCompress.Experiments.DirectoryInputs

namespace RCompress.Container.Transport

/-- Parsed execution items. Stored byte strings and widths are intentionally
    untouched. The header transformation needs a separate serialization
    lemma before any changed reference can be put back on the wire. -/
def piece (f : Nat → Nat) : Piece → Piece
  | .content h raw xs => .content (header f h) raw xs
  | v => v

def located (f : Nat → Nat) (a : Located) : Located :=
  ⟨f a.offset,{a.chunk with value := piece f a.chunk.value}⟩

def result (f : Nat → Nat) (r : Machine × Nat) := (machine f r.1,r.2)

variable {f : Nat → Nat} (ordered : Ordered f)
include ordered

theorem item (p : Policy) (s : Brotli.Standard) (m : Machine) (k i : Nat) (v : Piece) :
    transition p s (machine f m) k (f i) (piece f v) =
      (transition p s m k i v).map (result f) := by
  cases v with
  | padding => rfl
  | directory | footer =>
    simp only [transition,piece,machine]
    rw [apply_ite (Option.map (result f))];rfl
  | content h raw xs =>
    simp only [transition,piece,machine,header]
    change (decodeItem p s (bank f m.collected.bank) (f i) h.kind m.live k xs
      (codec f h.codec)).bind _ = _
    rw [decode ordered]
    cases decodeItem p s m.collected.bank i h.kind m.live k xs h.codec with
    | none => rfl
    | some pair =>
      obtain ⟨next,out⟩ := pair
      simp only [Option.bind_eq_bind,Option.bind_some]
      change ((collected f m.collected).add p.key (content f ⟨i,h,out⟩)).bind _ = _
      rw [add]
      cases m.collected.add p.key ⟨i,h,out⟩ <;> rfl

theorem run (p : Policy) (s : Brotli.Standard) (m : Machine) (k : Nat) (xs : List Located) :
    execute p s (machine f m) k (xs.map (located f)) =
      (execute p s m k xs).map (result f) := by
  induction xs generalizing m k with
  | nil => rfl
  | cons a xs ih =>
    rw [List.map_cons,execute,execute]
    change (transition p s (machine f m) k (f a.offset) (piece f a.chunk.value)).bind _ = _
    rw [item ordered]
    cases transition p s m k a.offset a.chunk.value with
    | none => rfl
    | some pair =>
      obtain ⟨t,j⟩ := pair
      exact ih t j

theorem replay {p : Policy} {s : Brotli.Standard} {m t : Machine} {k j : Nat} {xs : List Located}
    (valid : Run p s m k xs t j) :
    Run p s (machine f m) k (xs.map (located f)) (machine f t) j := by
  rw [← execute_iff,run ordered,execute_iff.mpr valid];rfl

end RCompress.Container.Transport

namespace RCompress.Container.Transport

/-- Observe finalization separately from layout acceptance. -/
def finish (p : Policy) (s : Brotli.Standard) (k : Nat) (xs : List Located) :
    Option (Archive × Nat) := do
  let r ← execute p s {} k xs
  if r.1.finished then some (r.1.exported,r.2) else none

def publish (f : Nat → Nat) (r : Archive × Nat) := (archive f r.1,r.2)

theorem end_ok (f : Nat → Nat) (m : Machine) : (machine f m).finished = m.finished := by
  rw [Bool.eq_iff_iff,Machine.finished_iff,Machine.finished_iff,closed]

theorem finish_eq {f : Nat → Nat} (ordered : Ordered f) (p : Policy) (s : Brotli.Standard)
    (k : Nat) (xs : List Located) :
    finish p s k (xs.map (located f)) = (finish p s k xs).map (publish f) := by
  have eq := run ordered p s {} k xs
  rw [show machine f {} = {} from rfl] at eq
  rw [finish,finish,eq]
  cases execute p s {} k xs with
  | none => rfl
  | some r =>
    obtain ⟨t,j⟩ := r
    simp only [result,Option.map_some,Option.bind_eq_bind,Option.bind_some,end_ok,export_eq]
    split <;> rfl

theorem finish_iff {p : Policy} {s : Brotli.Standard} {k j : Nat} {xs : List Located}
    {a : Archive} :
    finish p s k xs = some (a,j) ↔
      ∃ t, Run p s {} k xs t j ∧ t.Final ∧ t.exported = a := by
  rw [finish]
  constructor
  · intro hit
    obtain ⟨⟨t,left⟩,run,ok⟩ := Option.bind_eq_some_iff.mp hit
    dsimp only at ok
    split at ok
    next valid =>
      cases ok
      exact ⟨_,execute_iff.mp run,Machine.finished_iff.mp valid,rfl⟩
    next => contradiction
  · rintro ⟨t,run,valid,rfl⟩
    simp only [execute_iff.mpr run,Option.bind_eq_bind,Option.bind_some,Machine.finished_iff.mpr valid,
      ↓reduceIte]

end RCompress.Container.Transport
