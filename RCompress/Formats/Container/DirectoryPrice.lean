import RCompress.Formats.Container.DirectorySweep

namespace RCompress.Container.Placement
open SelfSize

/-- A fixed directory location. Offsets are measured with its bytes
    omitted. Only subsequent entries and possibly the first repeat
    pointer move when the new directory is inserted. -/
structure Template where
  before : List Entry
  later : List Entry
  repeated : Nat
  moves : Bool
  deriving Repr, BEq, DecidableEq

def relocate (x : Nat) (e : Entry) : Entry := { e with ptr := e.ptr+x }

def shifted (t : Template) (x : Nat) : Directory :=
  ⟨if t.moves then t.repeated+x else t.repeated, t.before ++ t.later.map (relocate x)⟩

def fixedBytes (e : Entry) := width e.head.length + e.head.length

def rowBytes (e : Entry) := width e.ptr + fixedBytes e

def payload (d : Directory) :=
  1 + width d.repeated + (d.entries.map rowBytes).sum

def span (d : Directory) := payload d + width (payload d)

def target (t : Template) (x : Nat) : Piece := .directory (shifted t x)

def Spans (t : Template) (xs : Bytes) :=
  ∃ c, Chunk.Word c xs ∧ c.value = target t xs.length

end RCompress.Container.Placement

namespace RCompress.Container.Placement
open SelfSize Activation Wire

def gates (offset : Nat) : Nat → List Nat
  | 0 => []
  | k+1 => (128^(k+1)-offset)::gates offset k

@[simp] theorem gates_length (a k : Nat) : (gates a k).length = k := by
  induction k with
  | zero => rfl
  | succ k ih => rw [gates,List.length_cons,ih]

theorem active_cons (t : Nat) (ts : List Nat) (x : Nat) :
    active (t::ts) x = active ts x + if t ≤ x then 1 else 0 := by simp [active,List.countP_cons]

theorem bracket (offset x k : Nat) :
    1+active (gates offset k) x = min (width (offset+x)) (k+1) := by
  induction k with
  | zero =>
    have p := (fits (offset+x)).1
    rw [gates,show active [] x = 0 from rfl];omega
  | succ k ih =>
    have cmp : width (offset+x) ≤ k+1 ↔ offset+x < 128^(k+1) := by
      rw [width,Varint.size_iff];simp
    rw [gates,active_cons]
    split <;> omega

theorem exact {a x : Nat} (fits : a+x < 2^63) :
    1+active (gates a 8) x = width (a+x) := by
  rw [bracket,Nat.min_eq_left (show width (a+x) ≤ 8+1 from (Varint.accepts_put fits).2)]

end RCompress.Container.Placement

namespace RCompress.Container.Placement
open SelfSize Activation

def moving (t : Template) : List Nat :=
  (if t.moves then [t.repeated] else []) ++ t.later.map Entry.ptr

def events (t : Template) := (moving t).flatMap (fun a => gates a 8)

def staticPart (t : Template) :=
  1 + (if t.moves then 1 else width t.repeated) + (t.before.map rowBytes).sum +
    (t.later.map (fun e => 1 + fixedBytes e)).sum

def charge (t : Template) (x : Nat) :=
  staticPart t + active (events t) x

def solve (t : Template) := Activation.solve frame (staticPart t) (events t)

end RCompress.Container.Placement

namespace RCompress.Container.Placement
open SelfSize Activation

theorem active_append (xs ys : List Nat) (x : Nat) :
    active (xs++ys) x = active xs x + active ys x := by
  rw [active,List.countP_append];rfl

theorem size_gates (xs : List Nat) :
    (xs.flatMap (fun a => gates a 8)).length = 8*xs.length := by
  induction xs with
  | nil => rfl
  | cons y ys ih =>
    rw [List.flatMap_cons,List.length_append,ih,gates_length,List.length_cons]
    omega

theorem size (t : Template) :
    (events t).length = 8*(t.later.length+t.moves.toNat) := by
  rw [events,size_gates,moving];cases t.moves <;> simp

theorem later_price (xs : List Entry) (x : Nat)
    (legal : ∀ e ∈ xs, e.ptr+x < 2^63) :
    ((xs.map (relocate x)).map rowBytes).sum =
      (xs.map (fun e => 1+fixedBytes e)).sum +
        active ((xs.map Entry.ptr).flatMap (fun a => gates a 8)) x := by
  induction xs with
  | nil => rfl
  | cons e xs ih =>
    obtain ⟨fit,rest⟩ := List.forall_mem_cons.mp legal
    rw [List.map_cons,List.map_cons,List.sum_cons,ih rest,List.map_cons,List.sum_cons,
      List.map_cons,List.flatMap_cons,active_append]
    have h : rowBytes (relocate x e) = width (e.ptr+x)+fixedBytes e := rfl
    rw [h,← exact fit]
    omega

theorem address (t : Template) (x : Nat) (ok : (shifted t x).Valid) :
    ∀ e ∈ t.later, e.ptr+x < 2^63 := by
  intro e mem
  exact (ok.2 (relocate x e) (List.mem_append_right _ (List.mem_map_of_mem mem))).1

theorem payload_eq {t : Template} {x : Nat} (ok : (shifted t x).Valid) :
    payload (shifted t x) = charge t x := by
  have rows := later_price t.later x (address t x ok)
  have fit := ok.1
  simp only [payload,shifted,List.map_append,List.sum_append,rows,charge,staticPart,
    events,moving,List.flatMap_append,active_append] at fit ⊢
  cases h : t.moves <;> simp only [h,↓reduceIte,Bool.false_eq_true,List.flatMap_cons,
    List.flatMap_nil,List.append_nil] at fit ⊢
  · rw [show active [] x = 0 from rfl];omega
  · rw [← exact fit];omega

end RCompress.Container.Placement

namespace RCompress.Container.Placement
open SelfSize Activation

theorem entry_length (e : Entry) : e.put.length = rowBytes e := by
  simp [Entry.put,blobBytes,rowBytes,fixedBytes,width]

theorem body_length (d : Directory) :
    (Piece.directory d).put.length = payload d := by
  have eq : (d.entries.flatMap Entry.put).length = (d.entries.map rowBytes).sum := by
    simp [List.length_flatMap,entry_length]
  rw [Piece.put,Directory.put,List.length_cons,List.length_append,eq,payload,width]
  omega

theorem span_eq (d : Directory) :
    (Chunk.put (.directory d)).length = span d := by
  rw [Chunk.put,blobBytes,List.length_append,body_length,span,width,Nat.add_comm]

theorem wire_price {t : Template} {x : Nat} (ok : (shifted t x).Valid) :
    (Chunk.put (target t x)).length = quote frame (staticPart t) (events t) x := by
  rw [target,span_eq,span,payload_eq ok];rfl

theorem exact_span {t : Template} (ok : (shifted t (Placement.solve t)).Valid) :
    (Chunk.put (target t (Placement.solve t))).length = Placement.solve t := by
  rw [wire_price ok]
  exact (optimal frame_mono _ _).1

theorem no_smaller {t : Template} {y : Nat} (ok : (shifted t y).Valid)
    (fits : (Chunk.put (target t y)).length ≤ y) :
    Placement.solve t ≤ y := by
  rw [wire_price ok] at fits
  exact (optimal frame_mono _ _).2 y fits

end RCompress.Container.Placement

namespace RCompress.Container.Placement.Trials
open Activation

def row (p : Nat) := Entry.mk p [3,2,0,0]

def shape (k n lag : Nat) (echo : Bool) : Template :=
  let base := 128^k-lag
  let rows := (List.range n).map fun i => row (base+4*i)
  ⟨[],rows,if echo then base else 0,echo⟩

/-- Measure wire length directly. Do not consult the activation table. -/
def actual (t : Template) (x : Nat) := (Chunk.put (target t x)).length

def roots (t : Template) :=
  let lo := actual t 0
  let hi := lo + 8*(t.later.length+1) + 8
  (List.range' lo (hi+1-lo)).filter (fun x => actual t x == x)

def selfConsistent : Template := ⟨[],[row 118],0,false⟩

end RCompress.Container.Placement.Trials
