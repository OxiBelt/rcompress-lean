import RCompress.Formats.Shared.TrimmedPair
import RCompress.Formats.Brotli.InspectBudget
import RCompress.Experiments.TradeRange

namespace RCompress.Shared.Selection
open Wire Brotli Resize Retention

structure Catalog where
  dictionary : File
  report : Report
  decoded : Bytes

/-- The dictionary limit is independent of the data stream's
    large-window flag. The latter is recovered by the parser. -/
def plan (s : Standard) (large : Bool) (limit : Nat) (dict xs : Bytes) : Option Catalog := do
  let f ← File.read large dict
  let (p,out) ← Retention.inspect s.context (f.compile s) true limit xs
  return ⟨f,p,out⟩

def Catalog.Valid (s : Standard) (large : Bool) (limit : Nat) (dict xs : Bytes)
    (q : Catalog) :=
  File.WireWord large q.dictionary dict ∧ q.decoded.length ≤ limit ∧
    Certificate s.context (q.dictionary.compile s) true xs q.decoded q.report

def ceiling (w : Window) := if w.large then 62 else 24
def Catalog.window (q : Catalog) (i : Nat) : Window := ⟨i,q.report.source.large⟩

def Catalog.menu (q : Catalog) :=
  frontier q.report.budget q.report.source.bits q.dictionary.lz.length (ceiling q.report.source)

variable {s : Standard} {large : Bool} {limit j k : Nat} {dict xs : Bytes} {q : Catalog}

theorem plan_iff : plan s large limit dict xs = some q ↔ q.Valid s large limit dict xs := by
  simp only [plan,Option.bind_eq_bind,Option.bind_eq_some_iff,File.read_iff,Prod.exists,
    Retention.inspect_iff,Option.pure_def,Option.some.injEq]
  constructor
  · rintro ⟨_,source,_,_,⟨credit,read⟩,rfl⟩
    exact ⟨source,credit,read⟩
  · rintro ⟨source,credit,read⟩
    exact ⟨_,source,_,_,⟨credit,read⟩,rfl⟩

theorem original (s : Standard) (large : Bool) (limit : Nat) (dict xs : Bytes) :
    (plan s large limit dict xs).map Catalog.decoded =
      Shared.decompress s large dict limit xs := by
  rw [plan,Shared.decompress]
  cases File.read large dict with
  | none => rfl
  | some f =>
    have read := Retention.equivalent s.context (f.compile s) true limit xs
    simp only [Option.bind_eq_bind,Option.bind_some,Shared.inflate,← read]
    cases Retention.inspect s.context (f.compile s) true limit xs with
    | none => rfl
    | some pair => cases pair;rfl

theorem menu_count (q : Catalog) :
    q.menu.length ≤ if q.report.source.large then 53 else 15 := by
  have bound := (output_sensitive q.report.budget q.report.source.bits
    q.dictionary.lz.length (ceiling q.report.source)).2
  unfold Catalog.menu ceiling at *
  split <;> simp_all

end RCompress.Shared.Selection
