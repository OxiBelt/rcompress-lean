import RCompress.Formats.Container.VarintRegister

namespace RCompress.Wire.Varint.Stream

/-- Number of examined bytes through the first stop, accumulated
    low-endian integer, and whether that stop has occurred. -/
structure Tile where
  used : Nat
  data : Nat
  closed : Bool
  deriving BEq, Repr, DecidableEq

namespace Tile

def zero : Tile := ⟨0,0,false⟩

def single (b : UInt8) : Tile :=
  if b.toNat < 128 then ⟨1,b.toNat,true⟩ else ⟨1,b.toNat-128,false⟩

def join (a b : Tile) : Tile :=
  if a.closed then a
  else ⟨a.used+b.used,a.data + 128^a.used*b.data,b.closed⟩

def fold : Bytes → Tile
  | [] => zero
  | b::bs => join (single b) (fold bs)

/-- Ordered pair reduction. The caller provides at most 2^h bytes.
    At a leaf, the empty lane is an identity. -/
def tree : Nat → Bytes → Tile
  | 0, [] => zero
  | 0, b::_ => single b
  | h+1, xs => join (tree h (xs.take (2^h))) (tree h (xs.drop (2^h)))

end Tile
end RCompress.Wire.Varint.Stream

namespace RCompress.Wire.Varint.Stream.Tile

@[simp] theorem left (b : Tile) : join zero b = b := by simp [join,zero]

@[simp] theorem right (a : Tile) : join a zero = a := by rcases a with ⟨n,d,_|_⟩ <;> simp [join,zero]

theorem assoc (a b c : Tile) : join (join a b) c = join a (join b c) := by
  cases ha : a.closed <;> cases hb : b.closed <;>
    simp [join,ha,hb,Nat.pow_add,Nat.mul_add,Nat.mul_assoc,Nat.add_assoc]

theorem concat (xs ys : Bytes) : fold (xs++ys) = join (fold xs) (fold ys) := by
  induction xs with
  | nil => exact (left _).symm
  | cons b bs ih => rw [List.cons_append,fold,fold,ih,assoc]

theorem scalar (h : Nat) (xs : Bytes) (len : xs.length ≤ 2^h) :
    tree h xs = fold xs := by
  induction h generalizing xs with
  | zero =>
    cases xs with
    | nil => rfl
    | cons b bs =>
      have short : bs = [] := List.eq_nil_of_length_eq_zero (by simpa using len)
      rw [short,tree,fold,fold,right]
  | succ h ih =>
    rw [Nat.pow_succ] at len
    rw [tree,ih _ (by rw [List.length_take];omega),ih _ (by rw [List.length_drop];omega),← concat,List.take_append_drop]

end RCompress.Wire.Varint.Stream.Tile

namespace RCompress.Wire.Varint.Stream.Tile

/-- A prefix relation with no preferred grouping or evaluation order. -/
inductive Describes : Bytes → Tile → Prop where
  | pending (xs) : High xs → Describes xs ⟨xs.length,value xs 0,false⟩
  | done {n body} (tail : Bytes) : Spells n body →
      Describes (body++tail) ⟨body.length,n,true⟩

variable {xs : Bytes} {t : Tile}

theorem Describes.bounds (ok : Describes xs t) :
    t.used ≤ xs.length ∧ t.data < 128^t.used := by
  cases ok with
  | pending => exact ⟨Nat.le_refl _,bound _⟩
  | done tail spells => exact ⟨by simp,spells.bounds.2⟩

theorem Describes.fits (ok : Describes xs t) (len : xs.length ≤ 9) :
    t.used ≤ 9 ∧ t.data < 2^63 :=
  ⟨Nat.le_trans ok.bounds.1 len,Nat.lt_of_lt_of_le ok.bounds.2
    (Nat.pow_le_pow_right (by decide : 0 < 128) (Nat.le_trans ok.bounds.1 len))⟩

end RCompress.Wire.Varint.Stream.Tile

namespace RCompress.Wire.Varint.Stream.Tile

theorem cons_high {b : UInt8} {xs : Bytes} {t : Tile}
    (hi : 128 ≤ b.toNat) (ok : Describes xs t) :
    Describes (b::xs) (join (single b) t) := by
  rw [single,ite_eq_right (by omega)]
  cases ok with
  | pending xs high =>
    simpa [join,value,Nat.add_comm] using
      Describes.pending (b::xs) (List.forall_mem_cons.mpr ⟨hi,high⟩)
  | done tail h =>
    simpa [join,Nat.add_comm] using Describes.done tail (.more b hi h)

theorem model (xs : Bytes) : Describes xs (fold xs) := by
  induction xs with
  | nil => exact .pending [] (by simp [High])
  | cons b bs ih =>
    rw [fold]
    by_cases low : b.toNat < 128
    · rw [single,ite_eq_left low]
      exact .done bs (.stop _ low)
    · exact cons_high (by omega) ih

theorem reduction {h : Nat} {xs : Bytes} (len : xs.length ≤ 2^h) :
    Describes xs (tree h xs) := by rw [scalar _ _ len];exact model _

end RCompress.Wire.Varint.Stream.Tile

namespace RCompress.Wire.Varint.Stream.Word

def width (q : Reg) := q.toNat.log2 / 7

def add (q : Reg) (t : Tile) : Nat :=
  let p := 128^width q
  q.toNat - p + p*t.data

def emit (q : Reg) (xs : Bytes) (t : Tile) : Gate Reg Result × Bytes :=
  let y := add q t
  let k := width q+t.used
  let next :=
    if t.closed then Gate.accept (y,spelling q.toNat ++ xs.take t.used)
    else if k < 9 then Gate.need (BitVec.ofNat 57 (y+128^k))
    else Gate.reject
  (next,xs.drop t.used)

def batch (q : Reg) (xs : Bytes) : Gate Reg Result × Bytes :=
  emit q xs (Tile.tree 4 (xs.take (9-width q)))

end RCompress.Wire.Varint.Stream.Word

namespace RCompress.Wire.Varint.Stream.Word

variable {a p r : Bytes} {t : Tile}

theorem span_eq (ok : Pending a) : width (save a) = a.length := by
  rw [width,saved ok,top];omega

theorem add_eq (ok : Pending a) (t : Tile) : add (save a) t = value a t.data := by
  unfold add
  dsimp only
  rw [span_eq ok,saved ok,witness,shift,Nat.mul_one,Nat.add_sub_cancel,shift a t.data]

theorem via (ok : Pending a) (xs : Bytes) :
    Stream.scanner.feed (.need a) xs = Stream.scanner.feed Stream.scanner.start (a++xs) := by
  have before : Stream.scanner.feed Stream.scanner.start a = (.need a,[]) :=
    reachable.mpr ⟨ok,rfl,rfl⟩
  rw [Scanner.resume,before]
  rfl

theorem emit_eq (ok : Pending a) (room : a.length+p.length ≤ 9)
    (last : a.length+p.length < 9 → r = []) (tile : Tile.Describes p t) :
    emit (save a) (p++r) t = scanner.feed (.need (save a)) (p++r) := by
  rw [trace ok]
  unfold emit
  rw [add_eq ok,span_eq ok,saved ok,spell ok.1]
  cases tile with
  | @done y body tail hit =>
    rw [List.length_append] at room
    have fits : field.accepts (value a y) (a++body) :=
      ⟨(separate ok.1).mpr ⟨_,hit,rfl⟩,by rw [List.length_append];omega⟩
    have h : Stream.scanner.feed (.need a) (body++(tail++r)) =
        (.accept (value a y,a++body),tail++r) :=
      Scanner.accepted_iff.mp ((suffix ok).mpr ⟨_,rfl,fits,rfl⟩)
    simp [List.append_assoc,h,project]
  | pending p hi =>
    have all : High (a++p) := by
      intro b mem
      exact (List.mem_append.mp mem).elim (ok.1 _) (hi _)
    rw [via ok,← List.append_assoc]
    by_cases short : a.length+p.length < 9
    · rw [last short,List.append_nil,List.append_nil]
      have keep : Pending (a++p) := ⟨all,by simpa using short⟩
      have hit : Stream.scanner.feed Stream.scanner.start (a++p) = (.need (a++p),[]) :=
        reachable.mpr ⟨keep,rfl,rfl⟩
      have saved' : witness (a++p) = value a (value p 0) + 128^(a.length+p.length) := by
        rw [witness,shift,Nat.mul_one,append,List.length_append]
      simp [hit,short,project,save,saved']
    · rw [nine_high all (by rw [List.length_append];omega)]
      simp [short,project]

end RCompress.Wire.Varint.Stream.Word

namespace RCompress.Wire.Varint.Stream.Word

theorem reduce {a : Bytes} (ok : Pending a) (xs : Bytes) :
    batch (save a) xs = scanner.feed (.need (save a)) xs := by
  rw [batch,span_eq ok]
  let w := 9-a.length
  have small := ok.2
  have lim : a.length+(xs.take w).length ≤ 9 := by
    rw [List.length_take];unfold w;omega
  have last : a.length+(xs.take w).length < 9 → xs.drop w = [] := by
    intro short
    rw [List.length_take] at short
    exact List.drop_eq_nil_of_le (by unfold w at *;omega)
  have tile := Tile.reduction (h := 4) (xs := xs.take w) (by omega)
  have := emit_eq ok lim last tile
  rw [List.take_append_drop] at this
  exact this

theorem valid {q : Reg} (good : admissible q) (xs : Bytes) :
    batch q xs = scanner.feed (.need q) xs := by
  obtain ⟨a,ok,rfl⟩ := (admissible_iff q).mp good
  exact reduce ok xs

theorem exact {xs raw tail : Bytes} {n : Nat} :
    batch 1 xs = (.accept (n,raw),tail) ↔
    field.accepts n raw ∧ xs = raw++tail := by
  change batch (save []) xs = _ ↔ _
  rw [reduce start_ok,← Scanner.accepted_iff]
  exact read_iff

theorem safe_add {a xs : Bytes} {t : Tile} (ok : Pending a) (h : Tile.Describes xs t)
    (room : a.length+xs.length ≤ 9) :
    add (save a) t < 2^63 := by
  have len := Nat.le_trans (Nat.add_le_add_left h.bounds.1 a.length) room
  rw [add_eq ok,shift]
  apply Nat.lt_of_lt_of_le _ (Nat.pow_le_pow_right (by decide : 0 < 128) len)
  rw [Nat.pow_add]
  have diff : 128^a.length*(t.data+1) ≤ 128^a.length*128^t.used :=
    Nat.mul_le_mul_left _ h.bounds.2
  rw [Nat.mul_add,Nat.mul_one] at diff
  have := bound a
  omega

end RCompress.Wire.Varint.Stream.Word

namespace RCompress.Wire.Varint.Stream.BlockTest

def prefixBytes (k n : Nat) : Bytes :=
  (List.range k).map fun i => UInt8.ofNat (128+(n*37+79*i)%128)

def packet (n : Nat) : Bytes :=
  (List.range 9).map (fun i =>
    UInt8.ofNat ((n*71+i*29)%128 + if n.testBit i then 128 else 0)) ++ [0x81,0,255]

def cut (q : Word.Reg) (xs : Bytes) (i : Nat) : Gate Word.Reg Result × Bytes :=
  let (s,r) := Word.batch q (xs.take i)
  match s with
  | .need next => Word.batch next (r++xs.drop i)
  | _ => (s,r++xs.drop i)

def inspected (q : Word.Reg) (xs : Bytes) := min (9-Word.width q) xs.length

def used (q : Word.Reg) (xs : Bytes) := Word.scanner.calls (.need q) xs

theorem cost {a : Bytes} (ok : Pending a) (xs : Bytes) :
    used (Word.save a) xs ≤ inspected (Word.save a) xs := by
  rw [used,inspected,Word.work ok,Word.span_eq ok]
  have := steps ok xs
  have := scanner.cost (.need a) xs
  omega

end RCompress.Wire.Varint.Stream.BlockTest
