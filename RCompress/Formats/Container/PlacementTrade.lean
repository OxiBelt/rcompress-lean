import RCompress.Formats.Container.AllSizes
import RCompress.Formats.Container.DirectoryCredit

namespace RCompress.Container.Placement.Trade
open Builder Stream.Debt.Budget

structure Cost where
  bytes : Nat
  queue : Nat
  available : Nat
  deriving Repr, DecidableEq, BEq, Inhabited

def mass (rows : List Located) := weight (fun e => e.head.length) (rows.filterMap Located.entry)

/-- Observation of a materialized, structurally selected file. The
    directory is available for inspection after its last byte. Final
    acceptance must wait for EOF and any resource-level checks. -/
def measured (s : Split) (p : Profile) (d : Directory) : Cost :=
  ⟨(s.bytes p d).length,
   peak (fun e => e.head.length) Stream.Debt.start (s.file p d).entries,
   (Frame.put (p.convention.encode true) (s.front++[.directory d])).length⟩

def price (base pos left right span : Nat) : Cost :=
  ⟨base+span+3+SelfSize.width pos, max left right, pos+span⟩

def estimate (s : Split) (span : Nat) :=
  price (ptr (s.front++s.back)) s.pos (mass s.left) (mass s.right) span

theorem ptr_put (flags : UInt8) (ps : List Piece) : (Frame.put flags ps).length = ptr ps := by
  simp only [Frame.put,Frame.signature,ptr,endOffset,core,List.length_append,List.length_cons,
    List.length_nil,List.length_flatMap,List.map_map,Function.comp_def,Chunk.make_size]
  omega

theorem ready (s : Split) (f : UInt8) (d : Directory) :
    (Frame.put f (s.front++[.directory d])).length =
      s.pos + (Chunk.put (.directory d)).length := by
  rw [ptr_put]
  simp [Split.pos,ptr,endOffset,core,Chunk.make_size,Nat.add_assoc]

end RCompress.Container.Placement.Trade

namespace RCompress.Container.Placement.Trade
open Builder Stream.Debt.Budget

variable {s : Split} {d : Directory}

theorem foot (ok : s.pos < 2^63) :
    (Chunk.put (.footer s.footer)).length = 3+SelfSize.width s.pos := by
  have good : s.footer.Valid := ⟨by change 0 < 2^63;decide,ok⟩
  have empty : SelfSize.width 0 = 1 := by
    rw [SelfSize.width,Wire.Varint.put,ite_eq_left (by decide)];rfl
  rw [SelfSize.footer_length good,Split.footer,empty]

theorem extent (p : Profile) (ok : s.pos < 2^63) (d : Directory) :
    (s.bytes p d).length = ptr (s.front++s.back) + (Chunk.put (.directory d)).length +
      3 + SelfSize.width s.pos := by
  rw [Split.bytes,ptr_put]
  simp only [Split.complete,Split.insert,ptr,endOffset,core,List.map_append,List.sum_append,
    List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Chunk.make_size,foot ok]
  omega

theorem future_identical (s : Split) (d : Directory) :
    (s.moved d ++ [s.lastRow d]).filterMap Located.entry =
      (s.right.filterMap Located.entry).map (relocate (Chunk.put (.directory d)).length) := by
  rw [List.filterMap_append,Split.moved,rows_shift]
  have last : [s.lastRow d].filterMap Located.entry = [] := rfl
  rw [last,List.append_nil]

theorem outstanding (p : Profile) (plain : s.Plain) (hit : s.pick = some d) :
    peak (fun e => e.head.length) Stream.Debt.start (s.file p d).entries =
      max (mass s.left) (mass s.right) := by
  have no := plain.2.1
  rw [List.filterMap_append,List.append_eq_nil_iff] at no
  have eq : d.entries = s.left.filterMap Located.entry ++
      (s.moved d ++ [s.lastRow d]).filterMap Located.entry := by
    rw [future_identical]
    exact congrArg Directory.entries (Split.picked hit).2
  rw [Split.entries,Split.placement,List.append_assoc,List.cons_append,
    peak_at _ _ _ (s.slot d) s.pos d no.1 rfl eq,future_identical]
  simp only [mass,weight,List.map_map]
  rfl

theorem exact (p : Profile) (plain : s.Plain) (ok : s.allowed) (hit : s.pick = some d) :
    measured s p d = estimate s (Chunk.put (.directory d)).length := by
  rw [measured,extent _ (Split.allowed_iff.mp ok).1,outstanding p plain hit,ready]
  rfl

end RCompress.Container.Placement.Trade

namespace RCompress.Container.Placement.Trade
open SelfSize

theorem increment (p : Nat) : width (p+1) ≤ width p+1 := by
  have h := (fits p).2
  apply Wire.Varint.size_iff.mpr
  rw [Nat.pow_succ]
  omega

theorem growth {p q : Nat} (le : p ≤ q) : p + width q ≤ q + width p := by
  induction le with
  | refl => exact Nat.le_refl _
  | @step q _ ih =>
    have := increment q
    rw [Nat.succ_eq_add_one]
    omega

/-- When the position advances, the difference between availability
    and file length cannot decrease. The directory sizes cancel. -/
def Before (x y : Cost) := x.available + y.bytes ≤ y.available + x.bytes

theorem geometry (b l r x u v y : Nat) {p q : Nat} (le : p ≤ q) :
    Before (price b p l r x) (price b q u v y) := by
  have := growth le
  simp only [Before,price]
  omega

theorem same_width {p q : Nat} (b l r x u v y : Nat)
    (eq : width p = width q) (le : y ≤ x) :
    (price b q u v y).bytes ≤ (price b p l r x).bytes := by
  simp only [price];omega

theorem size_wins {x y : Cost} (order : Before x y) (le : x.bytes ≤ y.bytes) :
    x.available ≤ y.available := by
  unfold Before at order;omega

theorem time_wins {x y : Cost} (order : Before x y) (le : y.available ≤ x.available) :
    y.bytes ≤ x.bytes := by
  unfold Before at order;omega

/-- A strict difference in physical position need not make the
    ordering relation strict. At a width change the two deltas tie. -/
theorem equal_delta : 127 + width 128 = 128 + width 127 := by
  have h : 0 < width 127 := (fits _).1
  have one : width 127 ≤ 1 := Wire.Varint.size_iff.mpr ⟨by decide,by decide⟩
  have big : ¬width 128 ≤ 1 := fun e => (Nat.lt_irrefl 128) (Wire.Varint.size_iff.mp e).2
  have hi : width 128 ≤ 2 := Wire.Varint.size_iff.mpr ⟨by decide,by decide⟩
  omega

end RCompress.Container.Placement.Trade
