import RCompress.Formats.Container.PositiveThreshold

namespace RCompress.Container.Placement.Batch

def time (k : Nat) (p : Nat) := Stamp.mk p k

/-- Forward pass with the number of remaining chunks as the release.
    Padding occupies a position without introducing a row. -/
def rowsAt : Nat → List Located → List Stamp
  | _,[] => []
  | k,a::as => (a.entry.map fun e => time k e.ptr).toList ++ rowsAt (k-1) as

def firstAt : Nat → List Located → Option Stamp
  | _,[] => none
  | k,a::as => match a.echo with
    | some ptr => some (time k ptr)
    | none => firstAt (k-1) as

def catalog (cs : List Located) :=
  (firstAt cs.length cs).toList ++ rowsAt cs.length cs

end RCompress.Container.Placement.Batch

namespace RCompress.Container.Placement.Batch

theorem address_append (xs ys : List Stamp) (i : Nat) :
    addresses (xs++ys) i = addresses xs i ++ addresses ys i :=
  List.filterMap_append

theorem ready (cs : List Located) (n : Nat) (le : cs.length ≤ n) :
    addresses (rowsAt cs.length cs) n = (cs.filterMap Located.entry).map Entry.ptr := by
  induction cs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.length_cons] at le ⊢
    rw [rowsAt,address_append,List.filterMap_cons,Nat.add_sub_cancel,
      ih (by omega)]
    cases a.entry with
    | none => rfl
    | some e => simp [addresses,time,le]

theorem later (pre tail : List Located) :
    addresses (rowsAt (pre++tail).length (pre++tail)) tail.length =
      (tail.filterMap Located.entry).map Entry.ptr := by
  induction pre with
  | nil => exact ready _ _ (Nat.le_refl _)
  | cons a pre ih =>
    rw [List.cons_append,List.length_cons,rowsAt,address_append,
      Nat.add_sub_cancel,ih]
    have no : ¬ pre.length+tail.length+1 ≤ tail.length := by omega
    cases a.entry with
    | none => rfl
    | some e => simp [addresses,time,no]

end RCompress.Container.Placement.Batch

namespace RCompress.Container.Placement.Batch

theorem first_ready (cs : List Located) (n : Nat) (le : cs.length ≤ n) :
    addresses (firstAt cs.length cs).toList n = (cs.findSome? Located.echo).toList := by
  induction cs with
  | nil => rfl
  | cons a xs ih =>
    rw [List.length_cons] at le ⊢
    rw [firstAt,List.findSome?]
    cases a.echo with
    | some ptr => simp [time,addresses,le]
    | none => exact ih (by omega)

theorem enabled (pre tail : List Located) :
    addresses (firstAt (pre++tail).length (pre++tail)).toList tail.length =
      if (pre.findSome? Located.echo).isNone then (tail.findSome? Located.echo).toList else [] := by
  induction pre with
  | nil => exact first_ready _ _ (Nat.le_refl _)
  | cons a pre ih =>
    rw [List.cons_append,List.length_cons,firstAt,List.findSome?]
    cases a.echo with
    | some ptr =>
      have no : ¬ pre.length+tail.length+1 ≤ tail.length := by omega
      simp [time,addresses,no]
    | none => exact ih

theorem one (cs : List Located) :
    (firstAt cs.length cs).toList.length ≤ 1 := by
  cases firstAt cs.length cs <;> simp

end RCompress.Container.Placement.Batch

namespace RCompress.Container.Placement.Batch
open Builder

variable (s : Split)

theorem divide : rows (s.front++s.back) = s.left ++ s.right := by
  simp only [Split.left,rows,core,List.map_append,offsets_eq,locate_append];rfl

theorem size (s : Split) : s.right.length = s.back.length := by
  have len (i : Nat) (cs : List Chunk) : (locate i cs).length = cs.length := by
    induction cs generalizing i with
    | nil => rfl
    | cons c cs ih => rw [locate,List.length_cons,ih];rfl
  rw [Split.right,len,core,List.length_map]

theorem constant_dir : shifted s.template 0 = dir (s.front++s.back) := by
  have move : relocate 0 = id := by funext e;cases e;rfl
  rw [dir,divide,shifted,Split.template,expected,List.findSome?_append,List.filterMap_append,move]
  simp only [List.map_id,Nat.add_zero,ite_self]

theorem starts (s : Split) :
    moving s.template =
      (if (s.left.findSome? Located.echo).isNone then (s.right.findSome? Located.echo).toList
       else []) ++ (s.right.filterMap Located.entry).map Entry.ptr := by
  have eq (a b : Option Nat) :
      (if a.isNone && b.isSome then [(a.or b).getD 0] else []) =
        if a.isNone then b.toList else [] := by cases a <;> cases b <;> rfl
  simp only [moving,Split.template]
  exact congrArg (· ++ (s.right.filterMap Located.entry).map Entry.ptr)
    (eq (s.left.findSome? Located.echo) (s.right.findSome? Located.echo))

end RCompress.Container.Placement.Batch

namespace RCompress.Container.Placement.Batch
open Builder Activation

theorem timed (s : Split) :
    addresses (catalog (rows (s.front++s.back))) s.back.length = moving s.template := by
  rw [divide,catalog,address_append,← size,enabled,later,starts]

theorem one_gap (s : Split) (legal : (dir (s.front++s.back)).Valid) :
    Clock.reference frame (payload (dir (s.front++s.back)))
        (marks (catalog (rows (s.front++s.back)))) s.back.length =
      Placement.solve s.template := by
  rw [← constant_dir] at legal ⊢
  exact same legal (timed s)

theorem captures (cs : List Located) (n : Nat) :
    (rowsAt n cs).map Stamp.address = (cs.filterMap Located.entry).map Entry.ptr := by
  induction cs generalizing n with
  | nil => rfl
  | cons c cs ih =>
    rw [rowsAt,List.map_append,List.filterMap_cons,ih]
    cases c.entry <;> rfl

theorem compact (cs : List Located) :
    (catalog cs).length ≤ (cs.filterMap Located.entry).length + 1 := by
  have eq := congrArg List.length (captures cs cs.length)
  rw [List.length_map,List.length_map] at eq
  rw [catalog,List.length_append,eq]
  have := one cs
  omega

end RCompress.Container.Placement.Batch

namespace RCompress.Container.Placement.Batch.Stamps
open Experiments.Box

def alphabet : List Piece :=
  [.padding 0,.padding 126,data .whole [1],metadata (.repeated true) [],
    metadata .global [],metadata (.repeated false) []]

def casesAt : Nat → List (List Piece)
  | 0 => [[]]
  | k+1 => (casesAt k).flatMap fun vs => alphabet.map (·::vs)

def check (ps : List Piece) (j : Nat) : Bool :=
  let cs := Builder.rows ps
  let s : Split := ⟨ps.take (ps.length-j),ps.drop (ps.length-j)⟩
  shifted s.template 0 == Builder.dir ps &&
    addresses (catalog cs) j == moving s.template &&
    Activation.Clock.reference Activation.frame (payload (Builder.dir ps)) (marks (catalog cs)) j ==
      solve s.template

end RCompress.Container.Placement.Batch.Stamps
