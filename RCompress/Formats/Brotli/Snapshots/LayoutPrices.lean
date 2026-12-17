import RCompress.Formats.Brotli.Snapshots.FallbackFamily

namespace RCompress.Brotli.Snapshots
open Segment Segment.Lane

namespace Palette

/-- One retained payload count and three separate query charges.
    A window of consecutive bytes is a single logical probe. -/
structure Access where
  probes : Nat
  bytes : Nat
  extracts : Nat
  deriving Repr,BEq,DecidableEq

def window (s : Wire.Narrow.Segment) (i : Nat) : Access :=
  if s.stride = 0 then ⟨0,0,0⟩
  else ⟨1,Wire.IndexBits.needed (s.stride*i) s.stride,1⟩

def plus (a b : Access) : Access :=
  ⟨a.probes+b.probes,a.bytes+b.bytes,a.extracts+b.extracts⟩

/-- Trace indices denote actual live requests within a row. -/
def access (a : Storage) (n i : Nat) : Access :=
  match a with
  | .raw _ => ⟨1,8,0⟩
  | .ranked p =>
    let steps := (Ordinal.traverse (Ordinal.get Ordinal.weights) n (0,0)
      (p.fields.get i)).2
    plus (window p.fields i) ⟨steps,8*steps,0⟩
  | .direct p => plus (window p.dir.indices i) ⟨1,8,0⟩
  | .compact p =>
    plus (window p.dir.indices i) (window p.entries (p.dir.indices.get i))

structure Bill where
  retained : Nat
  queries : Access
  deriving Repr,BEq,DecidableEq

def dominate (a b : Bill) : Bool :=
  a.retained ≤ b.retained && a.queries.probes ≤ b.queries.probes &&
    a.queries.bytes ≤ b.queries.bytes && a.queries.extracts ≤ b.queries.extracts && decide (a ≠ b)

def quote (shared : Bool) (a : Storage) (n : Nat) (indices : List Nat) : Bill :=
  let extra := if !shared && a.form == .ranked then 2976 else 0
  ⟨a.bytes + extra,indices.foldl (fun c i => plus c (access a n i)) ⟨0,0,0⟩⟩

def forms : List Form := [.raw,.ranked,.direct,.compact]

def evaluate (m : Tile.Layout) (k : Nat) (shared : Bool) (ws : List Bytes)
    (n : Nat) (indices : List Nat) (method : Form) : Bill :=
  quote shared (prepare m k method ws) n indices

def frontier (cost : Form → Bill) :=
  forms.filter fun p => !(forms.any fun q => dominate (cost q) (cost p))

theorem frontier_iff (cost : Form → Bill) (p : Form) :
    p ∈ frontier cost ↔ ∀ q, dominate (cost q) (cost p) = false := by
  have all (q : Form) : q ∈ forms := by cases q <;> simp [forms]
  simp [frontier,all]

theorem efficient (cost : Form → Bill) (p : Form) :
    p ∈ frontier cost ↔ ∀ q,
    (cost q).retained ≤ (cost p).retained →
    (cost q).queries.probes ≤ (cost p).queries.probes →
    (cost q).queries.bytes ≤ (cost p).queries.bytes →
    (cost q).queries.extracts ≤ (cost p).queries.extracts → cost q = cost p := by
  rw [frontier_iff]
  simp only [←Bool.not_eq_true,dominate,Bool.and_eq_true,decide_eq_true_eq]
  grind

theorem raw (shared : Bool) (a : Array UInt64) (n : Nat) (is : List Nat) :
    quote shared (.raw a) n is = ⟨8*a.size,⟨is.length,8*is.length,0⟩⟩ := by
  have cost (acc : Access) (xs : List Nat) :
      xs.foldl (fun c i => plus c (access (.raw a) n i)) acc =
        ⟨acc.probes+xs.length,acc.bytes+8*xs.length,acc.extracts⟩ := by
    induction xs generalizing acc with
    | nil => simp
    | cons x xs ih =>
      rw [List.foldl_cons,ih,List.length_cons]
      simp only [plus,access,Access.mk.injEq]
      omega
  simp [quote,Storage.bytes,Storage.form,cost,show (Form.raw == Form.ranked) = false by decide]

end Palette

end RCompress.Brotli.Snapshots
