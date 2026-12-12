import RCompress.Formats.Container.Bank
import RCompress.Core.Related
import RCompress.Formats.Shared.Compile

namespace RCompress.Container

inductive Ingredient where
  | raw (plain : Bytes)
  | file (dictionary : Shared.File)
  deriving Repr, BEq, DecidableEq

namespace Ingredient

def chunk : Ingredient → Option Bytes
  | .raw xs => some xs
  | .file f => if f.lz.isEmpty then none else some f.lz

def tables : Ingredient → Option Shared.Tables
  | .raw _ => none
  | .file f => some f.tables

def material : Ingredient → Bytes
  | .raw xs => xs
  | .file f => f.lz

inductive From (p : Policy) (b : Bank) (k : Kind) (pos : Nat) : Ref → Ingredient → Prop where
  | raw {s data} : Reference p b k pos ⟨false,s⟩ data → From p b k pos ⟨false,s⟩ (.raw data)
  | file {s data f} : Reference p b k pos ⟨true,s⟩ data →
      Shared.File.WireWord true f data → From p b k pos ⟨true,s⟩ (.file f)

def resolve (p : Policy) (b : Bank) (k : Kind) (pos : Nat) (r : Ref) : Option Ingredient := do
  let data ← readRef p b k pos r
  if r.serialized then (Shared.File.read true data).map .file
  else some (.raw data)

theorem resolve_iff {p : Policy} {b : Bank} {k : Kind} {pos : Nat} {r : Ref} {a : Ingredient} :
    resolve p b k pos r = some a ↔ From p b k pos r a := by
  constructor
  · intro h
    obtain ⟨data,raw,more⟩ := Option.bind_eq_some_iff.mp h
    rcases r with ⟨s,source⟩
    cases s with
    | false => cases more;exact .raw (readRef_iff.mp raw)
    | true =>
      obtain ⟨_,parsed,rfl⟩ := Option.map_eq_some_iff.mp more
      exact .file (readRef_iff.mp raw) (Shared.File.read_iff.mp parsed)
  · intro h
    cases h with
    | raw got => simp [resolve,readRef_iff.mpr got]
    | file got word => simp [resolve,readRef_iff.mpr got,Shared.File.read_iff.mpr word]

end Ingredient

namespace Assembly

def streams (xs : List Ingredient) := xs.filterMap Ingredient.chunk
def overrides (xs : List Ingredient) := xs.filterMap Ingredient.tables

def Legal (xs : List Ingredient) := (streams xs).length ≤ 15 ∧ (overrides xs).length ≤ 1
instance (xs : List Ingredient) : Decidable (Legal xs) := by unfold Legal;infer_instance

def ordered (reverse : Bool) (xs : List Ingredient) :=
  if reverse then (streams xs).reverse else streams xs

def assemble (p : Policy) (xs : List Ingredient) : Shared.File :=
  ⟨(ordered p.reversePrefixes xs).flatten,(overrides xs).headD {}⟩

def Supplies (p : Policy) (bank : Bank) (k : Kind) (pos : Nat) (refs : List Ref) (f : Shared.File) :=
  ∃ items, Related (Ingredient.From p bank k pos) refs items ∧ Legal items ∧
    f.lz = (ordered p.reversePrefixes items).flatten ∧
    f.tables = (overrides items).headD {}

def get (p : Policy) (bank : Bank) (k : Kind) (pos : Nat) (refs : List Ref) :
    Option Shared.File := do
  let items ← refs.mapM (Ingredient.resolve p bank k pos)
  if Legal items then some (assemble p items) else none

variable {p : Policy} {bank : Bank} {k : Kind} {pos : Nat} {refs : List Ref} {f : Shared.File}

theorem get_iff : get p bank k pos refs = some f ↔ Supplies p bank k pos refs f := by
  have all (items : List Ingredient) :
      refs.mapM (Ingredient.resolve p bank k pos) = some items ↔
      Related (Ingredient.From p bank k pos) refs items :=
    Related.mapM (fun _ _ => Ingredient.resolve_iff)
  constructor
  · intro h
    obtain ⟨items,results,tail⟩ := Option.bind_eq_some_iff.mp h
    split at tail
    next ok => cases tail; exact ⟨_,(all _).mp results,ok,rfl,rfl⟩
    next => contradiction
  · rintro ⟨items,rel,legal,b1,b2⟩
    have eq : f = assemble p items := by cases f;congr
    simp [get,(all _).mpr rel,legal,eq]

theorem Supplies.good_tables (spec : Supplies p bank k pos refs f) : f.tables.Valid := by
  obtain ⟨items,rel,_,_,eq⟩ := spec
  rw [eq]
  cases h : overrides items with
  | nil => exact Shared.Tables.empty_valid
  | cons t ts =>
    have present : t ∈ overrides items := h.symm ▸ List.mem_cons_self
    obtain ⟨a,mem,hit⟩ := List.mem_filterMap.mp present
    obtain ⟨_,_,derived⟩ := rel.at_right mem
    cases derived with
    | raw => contradiction
    | file _ word => cases hit;exact word.1.2

theorem flatten_bound {xs : List Bytes} {m : Nat} (bound : ∀ a ∈ xs, a.length ≤ m) :
    xs.flatten.length ≤ xs.length*m := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    obtain ⟨first,tail⟩ := List.forall_mem_cons.mp bound
    have rest := ih tail
    rw [List.flatten_cons,List.length_append,List.length_cons,Nat.succ_mul]
    omega

theorem size {items : List Ingredient} {m : Nat} (legal : Legal items)
    (bound : ∀ a ∈ items, a.material.length ≤ m) :
    (assemble p items).lz.length ≤ 15*m := by
  have cap : (ordered p.reversePrefixes items).length ≤ 15 := by
    unfold ordered;split <;> simpa using legal.1
  refine Nat.le_trans (flatten_bound ?_) (Nat.mul_le_mul_right m cap)
  intro xs mem
  have found : xs ∈ streams items := by
    unfold ordered at mem
    split at mem <;> simpa using mem
  obtain ⟨v,vMem,hit⟩ := List.mem_filterMap.mp found
  have h := bound v vMem
  cases v with
  | raw => cases hit; exact h
  | file =>
    simp only [Ingredient.chunk] at hit
    split at hit
    next => contradiction
    next => cases hit;exact h

theorem Supplies.backwards (spec : Supplies p bank k pos refs f)
    {r : Ref} (mem : r ∈ refs) {addr : Nat} (internal : r.source.pointer = some addr) :
    addr < pos := by
  obtain ⟨_,rel,_⟩ := spec
  obtain ⟨_,_,used⟩ := rel.at_left mem
  cases used with
  | raw h | file h _ => exact h.backwards internal

theorem Supplies.restricted (spec : Supplies p bank k pos refs f)
    (repeated : k.repeatOnly = true) {r : Ref} (mem : r ∈ refs)
    {addr : Nat} (internal : r.source.pointer = some addr) :
    ∃ c, At Content.offset addr bank.chunks c ∧ c.header.kind.repeatOnly = true := by
  obtain ⟨_,rel,_⟩ := spec
  obtain ⟨_,_,used⟩ := rel.at_left mem
  have aux {ref : Ref} {bs : Bytes} (h : Reference p bank k pos ref bs)
      (pin : ref.source.pointer = some addr) :
      ∃ c, At Content.offset addr bank.chunks c ∧ c.header.kind.repeatOnly = true := by
    cases h with
    | resource neq => rw [repeated] at neq; contradiction
    | hash => contradiction
    | chunk _ index good =>
      obtain rfl := Option.some.inj pin
      exact ⟨_,index,good.1 repeated⟩
  cases used with
  | raw h | file h _ => exact aux h internal

end Assembly
end RCompress.Container
