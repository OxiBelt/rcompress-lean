import RCompress.Formats.Container.PlacementTrade
import RCompress.Formats.Container.PacketCredit

import RCompress.Formats.Container.Store

namespace RCompress.Container.Gaps
open Builder

variable {k : Nat}

def pad (n : Nat) := List.replicate n (Piece.padding 0)
def cell (i : Fin k) := pad i.val ++ Store.piece [] :: pad (k-1-i.val)
def pieces (xs : List (Fin k)) := xs.flatMap cell

def items (base : Nat) (xs : List (Fin k)) :=
  locate base (core (pieces xs))

def fields (base : Nat) : List (Fin k) → List Located
  | [] => []
  | i::is => ⟨base+i.val,Chunk.make (Store.piece [])⟩ :: fields (base+(k+3)) is

def headers (base : Nat) : List (Fin k) → List Entry
  | [] => []
  | i::is => ⟨base+i.val,[3,2,0,0]⟩ :: headers (base+(k+3)) is

def data (c : Convention) (xs : List (Fin k)) := Frame.put (c.encode true) (pieces xs)

theorem record : Chunk.make (Store.piece []) =
    ⟨[3],3,.content Store.header [2,0,0] []⟩ := by
  change Chunk.mk (Wire.Varint.put 3) 3 _ = _
  rw [Wire.Varint.put,ite_eq_left (by decide)];rfl

theorem blank : Chunk.make (.padding 0) = ⟨[0],0,.padding 0⟩ := by
  change Chunk.mk (Wire.Varint.put 0) 0 _ = _
  rw [Wire.Varint.put,ite_eq_left (by decide)];rfl

theorem widths (n : Nat) : ((core (pad n)).map Chunk.size).sum = n := by
  simp [core,pad,blank,Chunk.size,List.sum_replicate_nat]

theorem extent (i : Fin k) : ((core (cell i)).map Chunk.size).sum = k+3 := by
  have before := widths i.val
  have after := widths (k-1-i.val)
  unfold core at *
  rw [cell,List.map_append,List.map_append,List.sum_append,before,
    List.map_cons,List.map_cons,List.sum_cons,after,record]
  change i.val + (4+(k-1-i.val)) = _
  omega

theorem end_pos (base : Nat) (xs : List (Fin k)) :
    endOffset base (core (pieces xs)) = base + (k+3)*xs.length := by
  induction xs with
  | nil => simp [pieces,core,endOffset]
  | cons i is ih =>
    have h := extent i
    simp only [endOffset,core,pieces,List.flatMap_cons,List.map_append,List.sum_append] at *
    rw [h,List.length_cons,Nat.mul_succ]
    omega

theorem data_size (c : Convention) (xs : List (Fin k)) :
    (data c xs).length = 5+(k+3)*xs.length := by
  rw [data,Placement.Trade.ptr_put,ptr,end_pos]

end RCompress.Container.Gaps

namespace RCompress.Container.Gaps
open Builder

variable {α : Type} {k : Nat}

theorem skip (f : Located → Option α)
    (empty : ∀ b, f ⟨b,Chunk.make (.padding 0)⟩ = none)
    (i n : Nat) (xs : List Piece) :
    (locate i (core (pad n++xs))).filterMap f = (locate (i+n) (core xs)).filterMap f := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    have eq : pad (n+1) = Piece.padding 0 :: pad n := List.replicate_succ ..
    rw [eq,List.cons_append,core,List.map_cons,locate,List.filterMap_cons,empty]
    have one : (Chunk.make (.padding 0)).size = 1 := by rw [blank];rfl
    rw [one]
    change (locate (i+1) (core (pad n++xs))).filterMap f = _
    rw [ih,show i+1+n = i+(n+1) by omega]

theorem filtered (f : Located → Option α)
    (empty : ∀ b, f ⟨b,Chunk.make (.padding 0)⟩ = none)
    (base : Nat) (xs : List (Fin k)) :
    (items base xs).filterMap f = (fields base xs).filterMap f := by
  induction xs generalizing base with
  | nil => rfl
  | cons i is ih =>
    have eq : pieces (i::is) =
        pad i.val ++ Store.piece [] :: (pad (k-1-i.val) ++ pieces is) := by
      rw [pieces,List.flatMap_cons,cell,List.append_assoc,List.cons_append];rfl
    rw [items,eq,skip f empty,core,List.map_cons,locate,List.filterMap_cons,
      fields,List.filterMap_cons]
    have four : (Chunk.make (Store.piece [])).size = 4 := by rw [record];rfl
    have h := skip f empty (base+i.val+4) (k-1-i.val) (pieces is)
    rw [show base+i.val+4+(k-1-i.val) = base+(k+3) by omega] at h
    rw [four]
    unfold items at ih
    unfold core at h ih
    rw [h,ih]

end RCompress.Container.Gaps

namespace RCompress.Container.Gaps
open Builder

variable {k : Nat}

theorem entries (base : Nat) (xs : List (Fin k)) :
    (items base xs).filterMap Located.entry = headers base xs := by
  rw [filtered _ (by intro b;rfl)]
  induction xs generalizing base with
  | nil => rfl
  | cons i is ih =>
    rw [fields,List.filterMap_cons,ih,headers,record]
    rfl

theorem rows_eq (xs : List (Fin k)) : rows (pieces xs) = items 5 xs := by
  rw [rows,offsets_eq];rfl

theorem skeleton (base : Nat) (xs : List (Fin k)) :
    (items base xs).filterMap Located.directory = [] ∧
    (items base xs).filterMap Located.footer = [] ∧
    (items base xs).filterMap Located.echo = [] ∧
    (items base xs).filterMap event = List.replicate xs.length (.part .whole) := by
  rw [filtered _ (by intro b;rfl),filtered _ (by intro b;rfl),
    filtered _ (by intro b;rfl),filtered _ (by intro b;rfl)]
  induction xs generalizing base with
  | nil => exact ⟨rfl,rfl,rfl,rfl⟩
  | cons i is ih =>
    obtain ⟨a,b,c,d⟩ := ih (base+(k+3))
    rw [fields,List.filterMap_cons,List.filterMap_cons,List.filterMap_cons,List.filterMap_cons,
      a,b,c,d,List.length_cons,List.replicate_succ]
    exact ⟨rfl,rfl,rfl,rfl⟩

theorem directory (xs : List (Fin k)) : dir (pieces xs) = ⟨0,headers 5 xs⟩ := by
  rw [dir,expected,rows_eq,entries,← List.head?_filterMap,(skeleton ..).2.2.1];rfl

theorem injective {a b : List (Fin k)} (base : Nat) (h : headers base a = headers base b) :
    a = b := by
  induction a generalizing base b with
  | nil => cases b <;> simp [headers] at *
  | cons i is ih =>
    cases b with
    | nil => contradiction
    | cons j js =>
      rw [headers,headers] at h
      obtain ⟨head,rest⟩ := List.cons.inj h
      have e := congrArg Entry.ptr head
      have same : i = j := Fin.ext (Nat.add_left_cancel e)
      rw [same,ih _ rest]

theorem distinguishes {a b : List (Fin k)} :
    dir (pieces a) = dir (pieces b) ↔ a = b := by
  rw [directory,directory]
  exact ⟨fun h => injective 5 (congrArg Directory.entries h),by rintro rfl;rfl⟩

end RCompress.Container.Gaps
