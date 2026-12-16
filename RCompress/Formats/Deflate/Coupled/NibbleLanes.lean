import RCompress.Formats.Deflate.Coupled.NibblePack

namespace RCompress.Deflate.Coupled.Nibble
open RCompress.Deflate.Dynamic LZ Wire PrefixCode

def lane (a : Window) (xy : UInt8 × UInt8) := fuse (offset a xy.1) (offset a xy.2)

def payloadBytes (a : Window) : Bytes → Bytes
  | [] => [fuse 15 0]
  | [x] => [fuse (offset a x) 15]
  | x::y::xs => lane a (x,y) :: payloadBytes a xs

def restore (a : Window) (d : Nat) := UInt8.ofNat (a.val+d)
def recover (a : Window) (u : UInt8) := (restore a (first u),restore a (second u))

abbrev Batch := List (UInt8 × UInt8)
def source (ps : Batch) := ps.flatMap (fun xy => [xy.1,xy.2])
def forward (a : Window) (ps : Batch) := ps.map (lane a)
def backward (a : Window) (us : Bytes) := us.map (recover a)

theorem shift {a : Window} {x : UInt8} (ok : contains a x) :
    restore a (offset a x) = x := by
  rw [restore,(relative ok).2,UInt8.ofNat_toNat]

theorem undo {a : Window} {d : Nat} (hi : d < 15) :
    contains a (restore a d) ∧ offset a (restore a d) = d := by
  unfold restore contains offset
  rw [UInt8.toNat_ofNat',Nat.mod_eq_of_lt (by omega)]
  omega

theorem reverseLane {a : Window} {x y : UInt8} (p : contains a x) (q : contains a y) :
    first (lane a (x,y)) < 15 ∧ second (lane a (x,y)) < 15 ∧
      recover a (lane a (x,y)) = (x,y) := by
  have l := (relative p).1
  have r := (relative q).1
  obtain ⟨e,f⟩ := split (x := offset a x) (y := offset a y) (by omega) (by omega)
  simp [lane,recover,e,f,shift p,shift q,l,r]

theorem mapBatch (a : Window) (ps : Batch) (tail : Bytes) :
    payloadBytes a (source ps ++ tail) = forward a ps ++ payloadBytes a tail := by
  induction ps with
  | nil => rfl
  | cons pair ps ih =>
    change lane a pair :: payloadBytes a (source ps ++ tail) =
      lane a pair :: (forward a ps ++ payloadBytes a tail)
    rw [ih]

theorem reverseBatch {a : Window} {ps : Batch} (ok : Within a (source ps)) :
    backward a (forward a ps) = ps := by
  induction ps with
  | nil => rfl
  | cons pair ps ih =>
    change Within a (pair.1::pair.2::source ps) at ok
    obtain ⟨one,all⟩ := List.forall_mem_cons.mp ok
    obtain ⟨two,next⟩ := List.forall_mem_cons.mp all
    change recover a (lane a (pair.1,pair.2)) :: backward a (forward a ps) = _
    rw [(reverseLane one two).2.2,ih next]

theorem group (a : Window) (batches : List Batch) (tail : Bytes) :
    payloadBytes a (batches.flatMap source ++ tail) =
      batches.flatMap (forward a) ++ payloadBytes a tail := by
  induction batches with
  | nil => rfl
  | cons b bs ih =>
    rw [List.flatMap_cons,List.append_assoc,mapBatch,ih,List.flatMap_cons,List.append_assoc]

theorem size (a : Window) (xs : Bytes) :
    (payloadBytes a xs).length = xs.length/2+1 := by
  match xs with
  | [] | [_] => simp [payloadBytes]
  | _::_::zs =>
    rw [payloadBytes,List.length_cons,size a zs,List.length_cons,List.length_cons]
    omega

end RCompress.Deflate.Coupled.Nibble
