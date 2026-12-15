import RCompress.Formats.Container.DirectoryScanner

namespace RCompress.Wire.Recurrence

variable {σ τ α : Type}

abbrev Mode (σ τ : Type) := Words.Mode σ τ

def update (old : τ) : Gate σ τ → Option (Mode σ τ)
  | .reject => none
  | .accept x => some (.boundary x)
  | .need s => some (.inside old s)

def consume (select : τ → Scanner σ τ) : Consumer (Mode σ τ) τ where
  step mode b := match mode with
    | .boundary q => match (select q).start with
      | .need s => update q ((select q).next s b)
      | _ => none
    | .inside q s => update q ((select q).next s b)
  close mode := match mode with
    | .boundary q => some q
    | .inside .. => none

def run (select : τ → Scanner σ τ) (q : τ) :=
  (consume select).finish (.boundary q)

theorem transfer (select : τ → Scanner σ τ) (q : τ) (g : Gate σ τ) (xs : Bytes) :
    (update q g).bind (fun next => (consume select).finish next xs) =
      ((select q).fromState g xs).bind (fun (v,tail) => run select v tail) := by
  induction xs generalizing g with
  | nil =>
    cases g with
    | need | reject => rfl
    | accept u => rw [Scanner.accept_eq];rfl
  | cons b xs ih =>
    cases g with
    | reject => rfl
    | accept u => rw [Scanner.accept_eq];rfl
    | need s =>
      rw [update,Option.bind_some,Consumer.first,Scanner.need_eq]
      exact ih _

def Positive (select : τ → Scanner σ τ) := ∀ q, ∃ s, (select q).start = .need s

def Models (select : τ → Scanner σ τ) (g : ByteGrammar α) (f : τ → α → Option τ) :=
  ∀ q xs v tail, (select q).read xs = some (v,tail) ↔
    ∃ a raw, g.accepts a raw ∧ xs = raw++tail ∧ f q a = some v

variable {sel : τ → Scanner σ τ} {g : ByteGrammar α} {f : τ → α → Option τ}

theorem first (live : Positive sel) (q : τ) {xs : Bytes} (ne : xs ≠ []) :
    run sel q xs = ((sel q).read xs).bind (fun (v,tail) => run sel v tail) := by
  obtain ⟨s,start⟩ := live q
  cases xs with
  | nil => contradiction
  | cons b xs =>
    conv => lhs;rw [run,Consumer.first]
    rw [Scanner.read,start,Scanner.need_eq]
    rw [show (consume sel).step (.boundary q) b = update q ((sel q).next s b) by simp [consume,start]]
    exact transfer sel q _ _

end RCompress.Wire.Recurrence

namespace RCompress.Wire.Recurrence
open ByteGrammar

variable {σ τ α : Type} {sel : τ → Scanner σ τ} {g : ByteGrammar α} {f : τ → α → Option τ}
    {q r : τ} {xs : Bytes} {out : List α}

theorem sound (live : Recurrence.Positive sel) (pos : ByteGrammar.Positive g)
    (law : Models sel g f) {q : τ} {xs : Bytes} (hit : run sel q xs = some r) :
    ∃ rows, Sequence g rows xs ∧ rows.foldlM f q = some r := by
  by_cases nil : xs = []
  · subst xs;exact ⟨[],.nil,hit⟩
  rw [first live q nil] at hit
  obtain ⟨⟨v,tail⟩,got,next⟩ := Option.bind_eq_some_iff.mp hit
  obtain ⟨a,raw,h,eq,result⟩ := (law ..).mp got
  have small : tail.length < xs.length := by
    rw [eq,List.length_append]
    have := pos _ _ h
    omega
  obtain ⟨as,parsed,done⟩ := sound (q := v) (xs := tail) live pos law next
  refine ⟨a::as,eq.symm ▸ Sequence.cons h parsed,?_⟩
  rw [List.foldlM_cons,result];exact done
termination_by xs.length

theorem complete (live : Recurrence.Positive sel) (pos : ByteGrammar.Positive g)
    (law : Models sel g f) (raw : Sequence g out xs) (done : out.foldlM f q = some r) :
    run sel q xs = some r := by
  induction raw generalizing q with
  | nil => exact done
  | @cons a bs as tail word rest ih =>
    rw [List.foldlM_cons] at done
    obtain ⟨v,hit,next⟩ := Option.bind_eq_some_iff.mp done
    have ne : bs++tail ≠ [] := by
      intro h
      have := pos _ _ word
      have len := congrArg List.length h
      rw [List.length_append,List.length_nil] at len;omega
    rw [first live q ne]
    exact Option.bind_eq_some_iff.mpr ⟨(v,tail),(law ..).mpr ⟨_,_,word,rfl,hit⟩,ih next⟩

theorem series (live : Recurrence.Positive sel) (pos : ByteGrammar.Positive g)
    (law : Models sel g f) :
    run sel q xs = some r ↔ ∃ rows, Sequence g rows xs ∧ rows.foldlM f q = some r := by
  refine ⟨sound live pos law,?_⟩
  rintro ⟨rows,raw,done⟩
  exact complete live pos law raw done

theorem packets (live : Recurrence.Positive sel) (pos : ByteGrammar.Positive g)
    (law : Models sel g f) (parts : List Bytes) :
    (consume sel).endPackets (.boundary q) parts =
      (ByteGrammar.series g parts.flatten).bind (fun rows => rows.foldlM f q) := by
  rw [Consumer.regroup]
  apply Option.ext
  intro y
  change run sel q _ = some y ↔ _
  simp only [series live pos law,Option.bind_eq_some_iff,series_iff pos]

end RCompress.Wire.Recurrence

namespace RCompress.Container.Stream.Match
open Wire

abbrev Waiting := Scanner.Both Reg Nat (Scanner.Both Reg Nat Buffer)
abbrev Cursor := Recurrence.Mode Waiting Carry

def input : Consumer Cursor Carry := Recurrence.consume row

theorem starts : Recurrence.Positive row := fun _ => ⟨_,rfl⟩

theorem models : Recurrence.Models row Entry.parser push := fun _ _ _ _ => row_iff

def feed (q : Carry) (parts : List Bytes) := input.endPackets (.boundary q) parts

theorem fold (q : Carry) (parts : List Bytes) :
    feed q parts =
      (ByteGrammar.series Entry.parser parts.flatten).bind (fun rows => rows.foldlM push q) :=
  Recurrence.packets starts Entry.positive models parts

theorem sequence {q r : Carry} {xs : Bytes} :
    input.finish (.boundary q) xs = some r ↔
      ∃ es, ByteGrammar.Sequence Entry.parser es xs ∧ es.foldlM push q = some r :=
  Recurrence.series starts Entry.positive models

theorem consumed {q r : Carry} {xs : Bytes}
    (ok : input.finish (.boundary q) xs = some r) :
    ∃ rows : List Entry, rows.foldlM push q = some r ∧ rows.length*2 ≤ xs.length := by
  obtain ⟨es,h,hit⟩ := sequence.mp ok
  exact ⟨_,hit,h.minimum (fun _ _ word => (Entry.valid word).2)⟩

end RCompress.Container.Stream.Match
