import RCompress.Cost.GroupLimit
import RCompress.Formats.Shared.TrimAvailable

namespace RCompress.Shared.Group
open Wire Brotli Retention Common

structure Input where
  bytes : Bytes
  limit : Nat
  deriving BEq, Repr

structure Record where
  input : Input
  report : Report
  decoded : Bytes

def Record.client (x : Record) : Client :=
  ⟨x.report.source.bits,Selection.ceiling x.report.source,x.report.budget⟩

def Record.Valid (s : Standard) (f : File) (r : Record) :=
  r.decoded.length ≤ r.input.limit ∧
    Certificate s.context (f.compile s) true r.input.bytes r.decoded r.report

def scan (s : Standard) (f : File) : List Input → Option (List Record)
  | [] => some []
  | x::xs => do
    let (p,out) ← Retention.inspect s.context (f.compile s) true x.limit x.bytes
    let rest ← scan s f xs
    return ⟨x,p,out⟩::rest

structure Batch where
  dictionary : File
  records : List Record

def Batch.clients (b : Batch) := b.records.map Record.client

def Batch.Valid (s : Standard) (large : Bool) (dict : Bytes) (inputs : List Input) (b : Batch) :=
  File.WireWord large b.dictionary dict ∧ b.records.map Record.input = inputs ∧
    ∀ r ∈ b.records, r.Valid s b.dictionary

def plan (s : Standard) (large : Bool) (dict : Bytes) (inputs : List Input) : Option Batch := do
  let f ← File.read large dict
  let records ← scan s f inputs
  return ⟨f,records⟩

variable {s : Standard} {large : Bool} {f : File} {dict : Bytes} {inputs : List Input}
  {b : Batch} {r : Record} {rs : List Record}

theorem scan_iff : scan s f inputs = some rs ↔
    rs.map Record.input = inputs ∧ ∀ r ∈ rs, r.Valid s f := by
  induction inputs generalizing rs with
  | nil => cases rs <;> simp [scan]
  | cons x xs ih =>
    simp only [scan,Option.bind_eq_bind,Option.bind_eq_some_iff,Prod.exists,
      inspect_iff,Option.pure_def,Option.some.injEq]
    constructor
    · rintro ⟨p,out,ok,tail,read,rfl⟩
      obtain ⟨eq,all⟩ := ih.mp read
      exact ⟨by simp [eq],List.forall_mem_cons.mpr ⟨ok,all⟩⟩
    · rintro ⟨shape,good⟩
      cases rs with
      | nil => contradiction
      | cons head rest =>
        obtain ⟨rfl,eq⟩ := List.cons.inj shape
        obtain ⟨first,later⟩ := List.forall_mem_cons.mp good
        exact ⟨_,_,first,_,ih.mpr ⟨eq,later⟩,rfl⟩

theorem plan_iff : plan s large dict inputs = some b ↔ b.Valid s large dict inputs := by
  simp only [plan,Option.bind_eq_bind,Option.bind_eq_some_iff,File.read_iff,scan_iff,
    Option.pure_def,Option.some.injEq]
  constructor
  · rintro ⟨_,file,_,rest,rfl⟩; exact ⟨file,rest⟩
  · rintro ⟨file,rest⟩; exact ⟨_,file,_,rest,rfl⟩

theorem domain : (plan s large dict inputs).isSome ↔
    ∃ f, File.WireWord large f dict ∧ ∀ x ∈ inputs, (inflate s f x.limit x.bytes).isSome := by
  have library (f : File) : (scan s f inputs).isSome ↔
      ∀ x ∈ inputs, (inflate s f x.limit x.bytes).isSome := by
    induction inputs with
    | nil => simp [scan]
    | cons head tail ih =>
      rw [scan,List.forall_mem_cons,← ih,inflate,← equivalent]
      cases Retention.inspect s.context (f.compile s) true head.limit head.bytes with
      | none => simp
      | some pair => cases pair;cases scan s f tail <;> simp
  simp only [plan,← library,← File.read_iff]
  cases File.read large dict with
  | none => simp
  | some f => cases h : scan s f inputs <;> simp [h]

end RCompress.Shared.Group
