import RCompress.Algorithms.ExchangeGate
import RCompress.Cost.RetentionWork

namespace RCompress.Zstd.Schedule
open Huffman Literals

/-- A reusable certificate of a fresh tree. Support is checked against
    each literal pool separately. -/
structure Seed where
  book : Book
  desc : Bytes
  spec : BookSpec book desc

abbrev Library := Bytes → List Seed

def original (xs : Bytes) (many : Training.varied xs) : Seed :=
  ⟨Training.book xs,Training.emit (Training.book xs),(Training.encoded many).1⟩

def trained : Library := fun xs =>
  if many : Training.varied xs then [original xs many] else []

def substitute (xs : Bytes) (many : Training.varied xs)
    (t : Exchange.Trial (Training.book xs)) : Seed :=
  let ok := Exchange.complete many t.ok
  ⟨t.altered,Training.emit t.altered,⟨_,(Dyadic.send_spec ok).1,ok⟩⟩

/-- Include both the trained tree and the best strictly improving
    terminal transfer. Local improvement is measured against the fresh
    tree, independent of whether this block could be stored more cheaply. -/
def pair : Library := fun xs =>
  if many : Training.varied xs then
    let b := Training.book xs
    let o := Exchange.summarize b xs
    let cost := Exchange.totalPrice b o xs.length
    let ts := Exchange.Trial.finalists b xs.length cost o
    let first := original xs many
    match ts.minOn? (Exchange.Trial.estimate xs.length o) with
    | none => [first]
    | some t =>
      if t.estimate xs.length o < cost then [first,substitute xs many t] else [first]
  else []

theorem pair_size (xs : Bytes) : (pair xs).length ≤ 2 := by
  rw [pair];split
  · dsimp only
    split
    · simp
    · split <;> simp
  · simp

/-- A new tree may be worth installing even if this section grows. -/
def Seed.use (s : Seed) (xs : Bytes) : Option Offer := do
  let cost ← preview s.book xs
  let n := xs.length
  let four := layout n || decide (1024 ≤ s.desc.length + cost)
  let m := s.desc.length +
    if four = layout n then cost else (packStreams s.book four xs).length
  if Encodable n m four then
    some ⟨(header 2 n m four).length + m,some s.book,fun _ => fresh s.book s.desc four xs⟩
  else none

variable {s : Seed} {xs : Bytes} {o : Offer}

theorem Seed.valid (used : s.use xs = some o) (cap : xs.length ≤ 131072) (old : Option Book) :
    Section old xs o.next o.data ∧ o.data.length = o.size := by
  obtain ⟨cost,pred,result⟩ := Option.bind_eq_some_iff.mp used
  obtain ⟨live,rfl⟩ := preview_exact.mp pred
  dsimp only at result
  generalize (layout xs.length || decide (1024 ≤
    s.desc.length + (packStreams s.book (layout xs.length) xs).length)) = four at result
  have eq : (s.desc.length + if four = layout xs.length then
        (packStreams s.book (layout xs.length) xs).length else (packStreams s.book four xs).length) =
      (s.desc ++ packStreams s.book four xs).length := by
    rw [List.length_append];split
    · subst four;rfl
    · rfl
  rw [eq] at result
  split at result
  next good =>
    cases result
    exact ⟨fresh_spec old s.spec live cap good, List.length_append⟩
  next => contradiction

theorem carry_stable (prior : Option Book) (xs : Bytes) :
    (carry prior xs).next = prior := by
  cases prior with
  | none => rfl
  | some b =>
    simp only [carry]
    split
    · rw [Proposal.improve];split
      · split <;> rfl
      · rfl
    · rfl

end RCompress.Zstd.Schedule
