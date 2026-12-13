import RCompress.Core.ByteSink
import RCompress.Prefix.ByteNumerals
import RCompress.Pipeline.LaneSchedule

namespace RCompress.Zstd.Huffman.Forward
open Wire PrefixCode

def Compact (b : Book) :=
  b.depth ≤ 11 ∧ b.widths.length ≤ 256 ∧ used b.widths b.depth = 2^b.depth

instance (b : Book) : Decidable (Compact b) := by unfold Compact;infer_instance

variable {b : Book} {s : Descending}

theorem transmitted {desc : Bytes} (ok : BookSpec b desc) : Compact b := by
  obtain ⟨_,_,full⟩ := ok
  exact ⟨full.2.1,full.capacity.2.2,full.capacity.2.1⟩

def byteTable (b : Book) := (table b).map Descending.narrow

theorem footprint (ok : Compact b) : (byteTable b).size ≤ 256 := by
  rw [byteTable,table,Array.size_map,Numerals.compile,List.size_toArray,Numerals.count]
  exact ok.2.1

def pushByte (tab : Array Descending.Code) (s : Descending) (x : UInt8) :=
  s.packed (tab[x.toNat]?.getD (Descending.narrow ⟨0,0⟩))

theorem sameStep (ok : Compact b) (ready : s.Ready) (x : UInt8) :
    pushByte (byteTable b) s x = push (table b) s x := by
  have fieldOK := Numerals.full b.ok x.toNat
  have size : (field (table b) x).size ≤ 11 := by
    rw [field,table,fieldOK.2.1]
    by_cases live : 0 < width b.widths x.toNat
    · exact Nat.le_trans ((width_spec live).depth_le b.ok) ok.1
    · omega
  rw [pushByte,byteTable,Array.getElem?_map,Option.getD_map]
  exact Descending.packed_eq ready fieldOK.1 size
    (Numerals.byte b.ok ok.2.2 ok.2.1 _)

theorem sameFold (ok : Compact b) (xs : Bytes) (ready : s.Ready) :
    xs.foldl (pushByte (byteTable b)) s = xs.foldl (push (table b)) s := by
  induction xs generalizing s with
  | nil => rfl
  | cons x xs ih =>
    rw [List.foldl_cons,List.foldl_cons,sameStep ok ready]
    exact ih (step b x ready).1

def scalar (tab : Array Descending.Code) (xs : Bytes) (phase : Nat) :=
  (xs.foldl (pushByte tab) (Descending.start phase)).output

theorem sameScalar (ok : Compact b) (xs : Bytes) (phase : Nat) :
    scalar (byteTable b) xs phase = emit (table b) phase xs := by
  rw [scalar,sameFold ok xs (Descending.initial phase).1];rfl

def vector (tab : Array Descending.Code) (xs : Bytes) (a b c d : Nat) :=
  let out := issue (pushByte tab) (chunk xs.length) (seed xs a b c d)
  joinFour out.a.dst.output out.b.dst.output out.c.dst.output out.d.dst.output

theorem sameVector (ok : Compact b) (xs : Bytes) (a v c d : Nat) :
    vector (byteTable b) xs a v c d = (Ticket.four a v c d).write (table b) xs := by
  rw [vector,lockstep _ (fits xs a v c d)]
  change joinFour (scalar (byteTable b) _ _) (scalar (byteTable b) _ _)
    (scalar (byteTable b) _ _) (scalar (byteTable b) _ _) = _
  rw [sameScalar ok,sameScalar ok,sameScalar ok,sameScalar ok]
  rfl

def encode (b : Book) (xs : Bytes) (ticket : Ticket) :=
  if Compact b then
    let tab := byteTable b
    match ticket with
    | .one u => scalar tab xs u
    | .four u v w z => vector tab xs u v w z
  else ticket.write (table b) xs

theorem encode_eq (b : Book) (xs : Bytes) (p : Ticket) :
    encode b xs p = p.write (table b) xs := by
  rw [encode]
  split
  next ok =>
    cases p
    · exact sameScalar ok xs _
    · exact sameVector ok xs _ _ _ _
  next => rfl

end RCompress.Zstd.Huffman.Forward
