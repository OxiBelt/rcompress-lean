import RCompress.Formats.Zstd.Joint.KeyColumns

namespace RCompress.Zstd.Joined.Stored.Compact.Layout
open Octets

inductive Plane where
  | a | b | c | d | e
  deriving Repr, BEq, DecidableEq, Inhabited

namespace Plane

def all : List Plane := [.a,.b,.c,.d,.e]

def Complete (ps : List Plane) := ∀ p, p ∈ ps

theorem full : Complete all := by intro p;cases p <;> simp [all]

def byte : Plane → Octets → UInt8
  | .a => Octets.a
  | .b => Octets.b
  | .c => Octets.c
  | .d => Octets.d
  | .e => Octets.e

def get : Plane → Columns → ByteArray
  | .a => Columns.a
  | .b => Columns.b
  | .c => Columns.c
  | .d => Columns.d
  | .e => Columns.e

def pass (t : Columns) (q : Octets) (p : Plane) (i : Nat) :=
  (get p t)[i]? == some (p.byte q)

def select (t : Columns) (q : Octets) : List Plane → List Nat → List Nat
  | [], ids => ids
  | p::ps, ids => select t q ps (ids.filter (pass t q p))

theorem once (t : Columns) (q : Octets) (ps : List Plane) (ids : List Nat) :
    select t q ps ids = ids.filter (fun i => ps.all (fun p => pass t q p i)) := by
  induction ps generalizing ids with
  | nil => symm;exact List.filter_eq_self.mpr (fun _ _ => rfl)
  | cons p ps ih =>
    rw [select,ih,List.filter_filter]
    apply List.filter_congr
    intro j _
    rw [List.all_cons,Bool.and_comm]

theorem read (x : Array Word) (p : Plane) (i : Nat) :
    (get p (columns x))[i]? = x[i]?.map (fun w => p.byte (Octets.split w)) := by
  cases p <;> simp only [get,columns,cell,column,Array.getElem?_map,byte]

theorem identifies {x y : Octets} (same : ∀ p : Plane, p.byte x = p.byte y) : x = y := by
  cases x;cases y
  rw [Octets.mk.injEq]
  exact ⟨same .a,same .b,same .c,same .d,same .e⟩

theorem agree {ps : List Plane} (ok : Complete ps) (x : Array Word) (q : Word) (i : Nat) :
    ps.all (fun p => pass (columns x) (Octets.split q) p i) = (x[i]? == some q) := by
  apply Bool.eq_iff_iff.mpr
  simp only [List.all_eq_true,pass,read,beq_iff_eq]
  cases x[i]? with
  | none => exact ⟨fun h => (by cases h .a (ok _)), fun h => by contradiction⟩
  | some w =>
    simp only [Option.map_some,Option.some.injEq]
    refine ⟨fun h => ?_,fun eq _ _ => by rw [eq]⟩
    have eq := identifies (x := Octets.split w) (y := Octets.split q) (fun p => h p (ok p))
    simpa only [Octets.decode] using congrArg Octets.merge eq

theorem scalar {ps : List Plane} (ok : Complete ps)
    (x : Array Word) (q : Word) (ids : List Nat) :
    select (columns x) (Octets.split q) ps ids = ids.filter fun i => x[i]? == some q := by
  rw [once]
  exact List.filter_congr (fun i _ => agree ok x q i)

theorem missing :
    let x : Array Word := #[0,4294967296]
    let q := Octets.split 0
    select (columns x) q [.a,.b,.c,.d] [0,1] = [0,1] ∧
    select (columns x) q all [0,1] = [0] := by
  decide +kernel

end Plane
end RCompress.Zstd.Joined.Stored.Compact.Layout
