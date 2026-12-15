import RCompress.Formats.Container.PlacementLimits

namespace RCompress.Container.Placement.Trade
open Builder

structure Left where
  pos : Nat
  seen : Nat
  last : Event
  deriving Repr, BEq, DecidableEq

structure Right where
  future : Nat
  first : Event
  largest : Option Nat
  deriving Repr, BEq, DecidableEq

abbrev View := Left × Right

def weight (a : Located) := (a.entry.map fun e => e.head.length).getD 0

def advance (z : Left) (a : Located) : Left :=
  ⟨z.pos+a.chunk.size,z.seen+weight a,(event a).getD z.last⟩

def retreat (a : Located) (z : Right) : Right :=
  let high := match a.entry with
    | none => z.largest
    | some e => some (z.largest.elim e.ptr (max e.ptr))
  ⟨weight a+z.future,(event a).getD z.first,high⟩

def beginL : Left := ⟨5,0,.other⟩
def beginR : Right := ⟨0,.other,none⟩

def views (cs : List Located) :=
  (cs.scanl advance beginL).zip (cs.scanr retreat beginR)

def leftOf (cs : List Located) : Left :=
  ⟨5+(cs.map (fun a => a.chunk.size)).sum,mass cs,
    (cs.filterMap event).getLast?.getD .other⟩

def rightOf (cs : List Located) : Right :=
  ⟨mass cs,(cs.filterMap event).headD .other,latest (cs.filterMap Located.entry)⟩

def describe (s : Split) : View := (leftOf s.left,rightOf s.right)

end RCompress.Container.Placement.Trade

namespace RCompress.Container.Placement.Trade
open Stream.Debt.Budget

theorem mass_add (cs ds : List Located) : mass (cs++ds) = mass cs+mass ds := by
  simp [mass,Stream.Debt.Budget.weight,List.filterMap_append]

theorem mass_one (a : Located) : mass [a] = Trade.weight a := by
  rw [mass,Stream.Debt.Budget.weight,List.filterMap_cons,Trade.weight]
  cases a.entry <;> simp

theorem mass_cons (a : Located) (cs : List Located) :
    mass (a::cs) = Trade.weight a + mass cs := by
  rw [← mass_one,← mass_add];rfl

theorem left_next (cs : List Located) (a : Located) :
    advance (leftOf cs) a = leftOf (cs++[a]) := by
  rw [advance,leftOf,leftOf,mass_add,mass_one,List.filterMap_append,
    List.getLast?_append,List.filterMap_cons]
  cases event a <;> simp [Nat.add_assoc]

theorem scan_left (cs : List Located) : cs.foldl advance beginL = leftOf cs :=
  online _ _ left_next [] cs

theorem right_next (cs : List Located) (a : Located) :
    retreat a (rightOf cs) = rightOf (a::cs) := by
  rw [retreat,rightOf,rightOf,mass_cons,List.filterMap_cons,List.filterMap_cons]
  cases event a <;> cases a.entry <;> simp [latest,List.max?_cons]

theorem scan_right (cs : List Located) : cs.foldr retreat beginR = rightOf cs := by
  induction cs with
  | nil => rfl
  | cons a cs ih => rw [List.foldr_cons,ih,right_next]

theorem count (cs : List Located) : (views cs).length = cs.length+1 := by
  simp [views]

theorem gap_view (as bs : List Located) :
    (views (as++bs))[as.length]? = some (leftOf as,rightOf bs) := by
  rw [List.getElem?_eq_getElem (by rw [count,List.length_append];omega)]
  simp only [views,List.getElem_zip,List.getElem_scanl,List.getElem_scanr,List.take_left,List.drop_left,
    scan_left,scan_right]

end RCompress.Container.Placement.Trade

namespace RCompress.Container.Placement.Trade
open Builder

theorem located (start : Nat) (cs : List Chunk) :
    (locate start cs).map Located.chunk = cs := by
  induction cs generalizing start with
  | nil => rfl
  | cons a cs ih => rw [locate,List.map_cons,ih]

theorem plain (ps : List Piece) : (rows ps).map Located.chunk = core ps := by
  rw [rows,offsets_eq,located]

theorem rows_length (ps : List Piece) : (rows ps).length = ps.length := by
  have h := congrArg List.length (plain ps)
  simpa [core] using h

theorem progress (s : Split) : (describe s).1.pos = s.pos := by
  have h := congrArg (List.map Chunk.size) (plain s.front)
  rw [List.map_map] at h
  change 5+(s.left.map (Chunk.size ∘ Located.chunk)).sum = _
  rw [Split.left,h];rfl

theorem agreement (s : Split) :
    (views (rows (s.front++s.back))).reverse[s.back.length]? = some (describe s) := by
  rw [Batch.divide,List.getElem?_reverse (by rw [count,List.length_append,Batch.size];omega)]
  rw [count,List.length_append,Batch.size,show s.left.length+s.back.length+1-1-s.back.length =
    s.left.length by omega]
  exact gap_view _ _

theorem lookup {ps : List Piece} {i : Nat} (le : i ≤ ps.length) :
    (views (rows ps)).reverse[i]? = some (describe (Batch.gap ps i)) := by
  have eq := agreement (Batch.gap ps i)
  rw [Batch.joined,Batch.back le] at eq
  exact eq

end RCompress.Container.Placement.Trade

namespace RCompress.Container.Placement.Trade

/-- Avoid constructing a copied header just to count its bytes. -/
def copied (a : Located) : Option Nat :=
  match a.chunk.value with
  | .content _ raw _ => some (a.chunk.lengthField.length+raw.length)
  | _ => none

def forward (z : Left) (a : Located) : Left :=
  ⟨z.pos+a.chunk.size,z.seen+(copied a).getD 0,(event a).getD z.last⟩

def backward (a : Located) (z : Right) : Right :=
  let high := if (copied a).isSome then some (z.largest.elim a.offset (max a.offset)) else z.largest
  ⟨(copied a).getD 0+z.future,(event a).getD z.first,high⟩

def scan (cs : List Located) :=
  (cs.scanl forward beginL).zip (cs.scanr backward beginR)

theorem saved (a : Located) : (copied a).getD 0 = weight a := by
  unfold copied weight Located.entry
  cases a.chunk.value <;> simp

theorem no_copy (cs : List Located) : scan cs = views cs := by
  have l : forward = advance := by
    funext z a
    rw [forward,saved];rfl
  have r : backward = retreat := by
    funext a z
    rw [backward,saved,retreat]
    rcases a with ⟨_,⟨_,_,piece⟩⟩
    cases piece <;> rfl
  rw [scan,l,r];rfl

end RCompress.Container.Placement.Trade
