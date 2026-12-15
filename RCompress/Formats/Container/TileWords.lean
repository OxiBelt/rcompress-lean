import RCompress.Formats.Container.OffsetBatch
import RCompress.Formats.Container.PacketCredit

import RCompress.Formats.Container.Store

namespace RCompress.Container.Tiles
open Builder

/-- A blank is the one-byte zero-length padding chunk. A bit
    encodes the hidden flag on a four-byte empty raw resource. -/
abbrev Tile := Option Bool
abbrev Word := List Tile

def span : Word → Nat
  | [] => 0
  | none::xs => span xs+1
  | some _::xs => span xs+4

def flags (hidden : Bool) : Flags := ⟨hidden,none⟩
def header (hidden : Bool) : Header := ⟨.data .whole (flags hidden),.raw⟩

def piece : Tile → Piece
  | none => .padding 0
  | some b => .item (header b) []

def copy (hidden : Bool) : Bytes := [3,2,0,if hidden then 1 else 0]

def entries : Nat → Word → List Entry
  | _, [] => []
  | b, none::xs => entries (b+1) xs
  | b, some h::xs => ⟨b,copy h⟩::entries (b+4) xs

/-- The initial common resource permits the all-padding word. -/
def source (xs : Word) := Store.piece [] :: xs.map piece
def split (xs : Word) : Placement.Split := ⟨source xs,[]⟩
def initial (c : Convention) (xs : Word) := Frame.put (c.encode true) (source xs)

theorem writable (v : Tile) : Chunk.Writable (piece v) := by
  cases v with
  | none => exact ⟨trivial,by decide⟩
  | some flag =>
    have valid : (header flag).Valid := by
      exact ⟨by simp [header,flags,Kind.Valid,Flags.Valid,Part.hidden],trivial⟩
    exact ⟨Piece.item_valid valid [],by cases flag <;> decide⟩

theorem cost (h : Bool) : (Chunk.make (piece (some h))).size = 4 := by
  rw [Chunk.make_size,Chunk.put,blobBytes]
  have three : (piece (some h)).put.length = 3 := by cases h <;> rfl
  rw [List.length_append,three,Wire.Varint.put,ite_eq_left (by decide)]
  rfl

theorem address (b : Nat) (h : Bool) :
    Located.entry ⟨b,Chunk.make (piece (some h))⟩ = some ⟨b,copy h⟩ := by
  have three : (piece (some h)).put.length = 3 := by cases h <;> rfl
  rw [Chunk.make,three,Wire.Varint.put,ite_eq_left (by decide)]
  cases h <;> rfl

theorem blank : (Chunk.make (piece none)).size = 1 := by
  change (Chunk.make (.padding 0)).size = _
  rw [Gaps.blank];rfl

end RCompress.Container.Tiles

namespace RCompress.Container.Tiles
open Builder

theorem emitted (xs : Word) (b : Nat) :
    (locate b (core (xs.map piece))).filterMap Located.entry = entries b xs ∧
    ((core (xs.map piece)).map Chunk.size).sum = span xs := by
  induction xs generalizing b with
  | nil => exact ⟨rfl,rfl⟩
  | cons t xs ih =>
    simp only [core,List.map_cons,List.sum_cons,locate,List.filterMap_cons]
    cases t with
    | none =>
      obtain ⟨a,h⟩ := ih (b+1)
      rw [blank,show Located.entry ⟨b,Chunk.make (piece none)⟩ = none from rfl,span,entries]
      exact ⟨a,(Nat.add_comm ..).trans (congrArg (·+1) h)⟩
    | some t =>
      obtain ⟨a,h⟩ := ih (b+4)
      rw [cost,address,span,entries]
      exact ⟨congrArg (List.cons _) a,(Nat.add_comm ..).trans (congrArg (·+4) h)⟩

theorem record (xs : Word) :
    (rows (source xs)).filterMap Located.entry = ⟨5,copy false⟩ :: entries 9 xs := by
  rw [rows,offsets_eq]
  have eq := (emitted xs 9).1
  change (locate 5 (Chunk.make (piece (some false)) :: core (xs.map piece))).filterMap _ = _
  rw [locate,List.filterMap_cons,address,cost]
  exact congrArg (List.cons _) eq

theorem cursor (xs : Word) : ptr (source xs) = 9+span xs := by
  change 5+(Chunk.size (Chunk.make (piece (some false)))+
    ((core (xs.map piece)).map Chunk.size).sum) = _
  rw [cost,(emitted xs 9).2]
  omega

theorem equal_length (c : Convention) (xs : Word) :
    (initial c xs).length = 9+span xs := by
  rw [initial,Placement.Trade.ptr_put,cursor]

theorem mass (xs : Word) (base : Nat) : 4*(entries base xs).length ≤ span xs := by
  induction xs generalizing base with
  | nil => exact Nat.le_refl _
  | cons t xs ih =>
    cases t with
    | none => rw [span,entries];have := ih (base+1);omega
    | some b => rw [span,entries,List.length_cons];have := ih (base+4);omega

end RCompress.Container.Tiles

namespace RCompress.Container.Tiles

theorem lower (xs : Word) (b : Nat) :
    ∀ e ∈ entries b xs, b ≤ e.ptr := by
  induction xs generalizing b with
  | nil => simp [entries]
  | cons t xs ih =>
    cases t with
    | none =>
      intro e h
      exact Nat.le_trans (Nat.le_succ b) (ih _ _ h)
    | some v =>
      rw [entries,List.forall_mem_cons]
      exact ⟨Nat.le_refl _,fun _ h => Nat.le_trans (Nat.le_add_right ..) (ih _ _ h)⟩

theorem injective (base : Nat) {xs ys : Word} (size : span xs = span ys)
    (key : entries base xs = entries base ys) : xs = ys := by
  induction xs generalizing ys base with
  | nil =>
    rcases ys with _|⟨_|h,ys⟩ <;> simp [span] at *
  | cons t xs ih =>
    rcases ys with _|⟨u,ys⟩
    · cases t <;> simp [span] at size
    cases t <;> cases u <;> rw [entries,entries] at key <;> rw [span,span] at size
    · exact congrArg (List.cons none) (ih _ (Nat.add_right_cancel size) key)
    · have bad := lower xs (base+1) _ (by rw [key];exact List.mem_cons_self)
      exact False.elim (Nat.not_succ_le_self _ bad)
    · have bad := lower ys (base+1) _ (by rw [← key];exact List.mem_cons_self)
      exact False.elim (Nat.not_succ_le_self _ bad)
    · obtain ⟨flag,tail⟩ := List.cons.inj key
      have h := congrArg Entry.head flag
      rename_i a b
      have eq : a = b := by cases a <;> cases b <;> simp_all [copy]
      rw [eq,ih _ (Nat.add_right_cancel size) tail]

end RCompress.Container.Tiles

namespace RCompress.Container.Tiles

def words : Nat → List Word
  | 0 => [[]]
  | 1 => [[none]]
  | 2 => [[none,none]]
  | 3 => [[none,none,none]]
  | n+4 => ((words (n+3)).map (none::·)) ++
      ((words n).map (some false::·)) ++ ((words n).map (some true::·))

theorem zero_iff (xs : Word) : span xs = 0 ↔ xs = [] := by
  rcases xs with _|⟨_|_,_⟩ <;> simp [span]

theorem members (xs : Word) (n : Nat) : xs ∈ words n ↔ span xs = n := by
  induction n using words.induct generalizing xs with
  | case1 => simp [words,zero_iff]
  | case2 =>
    rcases xs with _|⟨_|_,xs⟩ <;> simp [words,span,zero_iff]
  | case3 =>
    have one (ys : Word) : span ys = 1 ↔ ys = [none] := by
      rcases ys with _|⟨_|_,ys⟩ <;> simp [span,zero_iff]
    rcases xs with _|⟨_|_,xs⟩ <;> simp [words,span,one]
  | case4 =>
    have one (ys : Word) : span ys = 1 ↔ ys = [none] := by
      rcases ys with _|⟨_|_,ys⟩ <;> simp [span,zero_iff]
    have two (ys : Word) : span ys = 2 ↔ ys = [none,none] := by
      rcases ys with _|⟨_|_,ys⟩ <;> simp [span,one]
    rcases xs with _|⟨_|_,xs⟩ <;> simp [words,span,two]
  | case5 n i j =>
    rcases xs with _|⟨_|(_|_),xs⟩ <;>
      simp [words,List.mem_map,span,i,j] <;> omega

end RCompress.Container.Tiles
