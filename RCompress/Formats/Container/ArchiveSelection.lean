import RCompress.Formats.Container.AddressAlias
import RCompress.Experiments.Archive
import RCompress.Experiments.DirectoryInputs

namespace RCompress.Container.Transport.Alias
open Placement

theorem extent (p : Profile) (early : Bool) : (wire p early).length = 82 := by
  have yes := (Split.allowed_iff.mp (values early).1).1
  rw [wire,Trade.extent p yes,price,(values early).2.2.2.2]
  have both : (position early).front++(position early).back = pieces := by
    cases early <;> rfl
  rw [both,show Builder.ptr pieces = 53 from target.2.2]
  cases early <;> decide +kernel

end RCompress.Container.Transport.Alias

namespace RCompress.Container.Transport.Writer
open Placement Builder

def check : Piece → Bool
  | .padding n => decide (n < 2^63)
  | v => decide (Chunk.parser.all (Chunk.put v) = some (Chunk.make v))

theorem writable (v : Piece) : check v ↔ Chunk.Writable v := by
  have valid (a : Piece) :
      Chunk.parser.all (Chunk.put a) = some (Chunk.make a) ↔ Chunk.Writable a := by
    rw [Wire.ByteGrammar.all_iff]
    refine ⟨fun h => ?_,Chunk.written⟩
    have result := (Chunk.parser_iff.mp h).bounds
    exact ⟨result.2.2.2,result.1⟩
  cases v with
  | padding n => simp [check,Chunk.Writable,Piece.Valid,Piece.put]
  | _ => simp [check,valid]

def plain (ps : List Piece) : Bool :=
  ps.all check && ((rows ps).filterMap Located.directory).isEmpty &&
    ((rows ps).filterMap Located.footer).isEmpty

theorem source (ps : List Piece) : plain ps ↔ Trade.Source ps := by
  simp only [plain,Bool.and_eq_true,List.all_eq_true,writable,List.isEmpty_iff,
    and_assoc,Trade.Source]

inductive Refusal where
  | source
  | execution
  | unavailable
  deriving Repr, BEq, DecidableEq

structure Menu where
  original : Archive
  remaining : Nat
  sites : List Trade.Site
  deriving Repr, BEq

def prepare (p : Policy) (s : Brotli.Standard) (k : Nat) (ps : List Piece) :
    Except Refusal Menu := do
  if !plain ps then throw .source
  let some (a,j) := payload p s k ps | throw .execution
  return ⟨a,j,plan ps⟩

structure Prepared (p : Policy) (s : Brotli.Standard) (k : Nat) (ps : List Piece) where
  menu : Menu
  ready : prepare p s k ps = .ok menu

def openSource (p : Policy) (s : Brotli.Standard) (k : Nat) (ps : List Piece) :
    Except Refusal (Prepared p s k ps) :=
  match h : prepare p s k ps with
  | .error e => .error e
  | .ok menu => .ok ⟨menu,h⟩

variable {p : Policy} {s : Brotli.Standard} {k : Nat} {ps : List Piece}

def Prepared.write (checked : Prepared p s k ps) (i : Nat) :
    Except Refusal (Trade.Cost × Bytes) :=
  match checked.menu.sites[i]? with
  | none => .error .unavailable
  | some a => .ok (a.cost,Trade.render ps p.profile a)

theorem ready {menu : Menu} :
    prepare p s k ps = .ok menu ↔
      Trade.Source ps ∧ payload p s k ps = some (menu.original,menu.remaining) ∧
      menu.sites = Transport.plan ps := by
  rw [← source,prepare]
  cases eq : plain ps with
  | false => exact ⟨by intro h;contradiction,by intro h;cases h.1⟩
  | true =>
    cases h : payload p s k ps with
    | none =>
      constructor
      · intro bad;contradiction
      · intro bad;cases bad.2.1
    | some pair =>
      obtain ⟨a,j⟩ := pair
      constructor
      · intro h;cases h;exact ⟨rfl,rfl,rfl⟩
      · rcases menu with ⟨arch,left,l⟩
        rintro ⟨_,same,rows⟩
        cases same
        cases rows
        rfl

end RCompress.Container.Transport.Writer

namespace RCompress.Container.Transport.Writer
open Placement RCompress.Container.Stream

variable {p : Policy} {s : Brotli.Standard} {k : Nat} {ps : List Piece}
    (z : Prepared p s k ps) {i : Nat} {c : Trade.Cost} {xs : Bytes}

theorem Prepared.atIndex : z.write i = .ok (c,xs) ↔
    ∃ a, (Transport.plan ps)[i]? = some a ∧ c = a.cost ∧ xs = Trade.render ps p.profile a := by
  have eq := (Writer.ready.mp z.ready).2.2
  rw [Prepared.write,eq]
  cases h : (Transport.plan ps)[i]? with
  | none => simp
  | some a => simp [eq_comm]

theorem Prepared.available :
    (∃ j data, z.write j = .ok (c,data)) ↔ Transport.Optimal p s k ps c := by
  obtain ⟨good,h,_⟩ := Writer.ready.mp z.ready
  rw [← Transport.frontier good h,List.mem_map]
  constructor
  · rintro ⟨j,data,issued⟩
    obtain ⟨a,atJ,rfl,_⟩ := (Prepared.atIndex z).mp issued
    exact ⟨_,List.mem_of_getElem? atJ,rfl⟩
  · rintro ⟨a,mem,rfl⟩
    obtain ⟨j,atJ⟩ := List.mem_iff_getElem?.mp mem
    exact ⟨j,_,(Prepared.atIndex z).mpr ⟨_,atJ,rfl,rfl⟩⟩

theorem Prepared.sound (issued : z.write i = .ok (c,xs)) {parts : List Bytes}
    (same : parts.flatten = xs) (guarded : Bool) :
    xs.length = c.bytes ∧ Transport.Optimal p s k ps c ∧
      (Packed.decode guarded p s k full parts).map (fun t => (t.1.visible,t.2)) =
        some (z.menu.original.visible,z.menu.remaining) ∧
      ∀ m, Wire.Occupancy.Within (Packed.driver false p s k full)
        Pressure.packet (.header Frame.signature) xs m ↔ c.queue ≤ m := by
  obtain ⟨good,success,_⟩ := Writer.ready.mp z.ready
  obtain ⟨a,hit,rfl,rfl⟩ := (Prepared.atIndex z).mp issued
  have mem := List.mem_of_getElem? hit
  obtain ⟨run,_,best⟩ := Transport.chosen good success mem same guarded
  have eligible := ((Transport.optimal good success).mp mem).1
  rw [filtering,List.mem_filter] at eligible
  obtain ⟨_,_,_,file,len,_,cost,_⟩ := Joint.selected good
    ((Joint.present p.profile good).mp eligible.1)
  refine ⟨len,best,?_,?_⟩
  · rw [run,Option.map_some,publish,visible]
  · intro m
    rw [Packed.equivalent] at run
    rw [cost,← same]
    exact Pressure.budget run (by rw [same];exact Frame.parse_iff.mpr (inspect_iff.mp file).1) m

end RCompress.Container.Transport.Writer

namespace RCompress.Container.Transport.Writer

variable {p : Policy} {s : Brotli.Standard} {k : Nat} {ps : List Piece}

theorem opened (good : Placement.Trade.Source ps) {out : Archive × Nat}
    (ok : payload p s k ps = some out) :
    ∃ z, openSource p s k ps = .ok z ∧
      z.menu.original = out.1 ∧ z.menu.remaining = out.2 := by
  have h : prepare p s k ps = .ok ⟨out.1,out.2,plan ps⟩ :=
    ready.mpr ⟨good,ok,rfl⟩
  rw [openSource]
  split
  · rename_i he;rw [h] at he;contradiction
  · rename_i menu he;rw [h] at he;cases he;exact ⟨_,rfl,rfl,rfl⟩

theorem out_of_range (z : Prepared p s k ps) (i : Nat) :
    z.write i = .error .unavailable ↔ z.menu.sites.length ≤ i := by
  rw [Prepared.write]
  by_cases lt : i < z.menu.sites.length
  · rw [List.getElem?_eq_getElem lt]
    simp [Nat.not_le.mpr lt]
  · have le := Nat.le_of_not_gt lt
    rw [List.getElem?_eq_none le]
    simp [le]

end RCompress.Container.Transport.Writer
