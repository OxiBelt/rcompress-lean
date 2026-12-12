import RCompress.Formats.Deflate.Stored
import RCompress.Formats.Deflate.Fused

namespace RCompress.Deflate
open Wire LZ

/-- The bit position includes all preceding blocks. -/
inductive Block (rule : Dynamic.Rule) (w pos : Nat) (h : Bytes) :
    Bool → Bytes → Bits → Prop where
  | stored {last out bs} : Stored.Spec (padding (pos+3)) out bs →
      Block rule w pos h last out (last :: false :: false :: bs)
  | fixed {last out bs} : Fused.Within fixedLL fixedD w h out bs →
      Block rule w pos h last out (last :: true :: false :: bs)
  | dynamic {last out b fields bs} : Dynamic.HeaderSpec rule b fields →
      Fused.Within b.ll b.dd w h out bs →
      Block rule w pos h last out (last :: false :: true :: (fields ++ bs))

def readBlock (rule : Dynamic.Rule) (w pos : Nat) (h : Bytes) (k : Nat) :
    Bits → Option (Bool × Bytes × Bits)
  | last :: false :: false :: bs => (Stored.read (padding (pos+3)) k bs).map (last,·)
  | last :: true :: false :: bs => (Fused.read fixedLL fixedD w h k bs).map (last,·)
  | last :: false :: true :: bs => do
    let (b,r) ← Dynamic.readHeader rule bs
    (Fused.read b.ll b.dd w h k r).map (last,·)
  | _ => none

variable {rule : Dynamic.Rule} {w pos k : Nat} {h out : Bytes} {last : Bool}
  {bits tail : Bits}

theorem Block.progress (b : Block rule w pos h last out bits) : 3 ≤ bits.length := by
  cases b <;> simp <;> omega

theorem Block.read (b : Block rule w pos h last out bits) (le : out.length ≤ k)
    (tail : Bits) : readBlock rule w pos h k (bits ++ tail) = some (last,out,tail) := by
  cases b with
  | stored spec =>
    simp only [List.cons_append,readBlock]
    exact Option.map_eq_some_iff.mpr ⟨_,Stored.read_iff.mpr ⟨le,_,spec,rfl⟩,rfl⟩
  | fixed spec =>
    simp only [List.cons_append,readBlock]
    exact Option.map_eq_some_iff.mpr ⟨_,Fused.read_iff.mpr ⟨le,_,spec,rfl⟩,rfl⟩
  | @dynamic b fields bs head spec =>
    have read := (Dynamic.header_iff (bs := fields ++ (bs ++ tail)) (rest := bs ++ tail)).mpr
      ⟨_,head,rfl⟩
    simp only [List.cons_append,List.append_assoc,readBlock,read,Option.bind_eq_bind,
      Option.bind_some]
    exact Option.map_eq_some_iff.mpr ⟨_,Fused.read_iff.mpr ⟨le,_,spec,rfl⟩,rfl⟩

theorem readBlock_sound (e : readBlock rule w pos h k bits = some (last,out,tail)) :
    out.length ≤ k ∧ ∃ front, Block rule w pos h last out front ∧ bits = front ++ tail := by
  unfold readBlock at e
  split at e
  · obtain ⟨⟨_,_⟩,got,eq⟩ := Option.map_eq_some_iff.mp e
    cases eq
    obtain ⟨le,_,spec,rfl⟩ := Stored.read_iff.mp got
    exact ⟨le,_,.stored spec,rfl⟩
  · obtain ⟨⟨_,_⟩,got,eq⟩ := Option.map_eq_some_iff.mp e
    cases eq
    obtain ⟨le,_,spec,rfl⟩ := Fused.read_iff.mp got
    exact ⟨le,_,.fixed spec,rfl⟩
  · obtain ⟨⟨_,_⟩,header,body⟩ := Option.bind_eq_some_iff.mp e
    obtain ⟨_,head,rfl⟩ := Dynamic.header_iff.mp header
    obtain ⟨⟨_,_⟩,got,eq⟩ := Option.map_eq_some_iff.mp body
    cases eq
    obtain ⟨le,_,spec,rfl⟩ := Fused.read_iff.mp got
    exact ⟨le,_,.dynamic head spec,by simp⟩
  · contradiction

theorem expands_trim {p : Limits} {ts : List Token} :
    Expands p (retain p.window h) ts out ↔ Expands p h ts out := by
  induction ts generalizing h out with
  | nil => simp
  | cons t ts ih =>
    rw [expands_split,expands_split,step_retain]
    apply and_congr_right
    intro _
    rw [← ih (h := h ++ out.take t.size),← ih (h := retain p.window h ++ out.take t.size),
        retain_append]

def truncate (w : Nat) (h : Bytes) := retain (Fused.policy w).window h

theorem within_trim {ll dd : Alphabet} :
    Fused.Within ll dd w (truncate w h) out bits ↔ Fused.Within ll dd w h out bits := by
  simp only [Fused.Within,truncate,expands_trim]

theorem block_trim :
    Block rule w pos (truncate w h) last out bits ↔ Block rule w pos h last out bits := by
  constructor
  · intro b
    cases b with
    | stored s => exact .stored s
    | fixed s => exact .fixed (within_trim.mp s)
    | dynamic v s => exact .dynamic v (within_trim.mp s)
  · intro b
    cases b with
    | stored s => exact .stored s
    | fixed s => exact .fixed (within_trim.mpr s)
    | dynamic v s => exact .dynamic v (within_trim.mpr s)

end RCompress.Deflate
