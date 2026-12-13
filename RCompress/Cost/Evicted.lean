import RCompress.Formats.Shared.Backfill
import RCompress.Core.Numbering
import RCompress.Core.Bytes

namespace RCompress.Brotli.Rolling.Eviction
open LZ Wire

theorem onePass (x y : Bytes) : periodic (x++y) (x++y).length x.length = x := by
  apply List.ext_getElem
  · simp
  intro i _ hi
  have eq := periodic_read (h := x++y) (d := (x++y).length) hi
  have offset : origin (x++y) (x++y).length i = i := by
    rw [origin,Nat.sub_self,Nat.zero_add,Nat.mod_eq_of_lt (by simp;omega)]
  rw [lane,offset,List.getElem?_append_left hi,List.getElem?_eq_getElem hi,
    List.getElem?_eq_getElem (by simpa)] at eq
  exact Option.some.inj eq

def win := Window.mk 10 false

def suffix (k : Nat) := List.replicate (1008-k) (0 : UInt8)

variable {x dict : Bytes} {k : Nat}

theorem spill (a : x.length = k) (b : dict.length = k) (short : k ≤ 1008) :
    Link.result win dict.toArray (x++suffix k) k (k+k) = x ++ suffix k ++ (dict++x) := by
  have size : (x++suffix k).length = 1008 := by simp [a,suffix];omega
  have old : retain win.size (x++suffix k) = x++suffix k := by
    rw [retain,size,show win.size = 1008 by rfl,Nat.sub_self,List.drop_zero]
  rw [Link.result,fullView,old,List.toList_toArray,← List.append_assoc dict x]
  have len : (dict++x).length = k+k := by simp [a,b]
  have d : Link.dist win (x++suffix k) k = (dict++x++suffix k).length := by
    simp only [Link.dist,show win.size = 1008 by rfl,List.length_append,a,b,suffix,
      List.length_replicate];omega
  rw [d,← len,onePass]

theorem accepted (ctx : ContextTables) (src : Sources) (had : src.lz = dict.toArray)
    (a : x.length = k) (b : dict.length = k) (short : k ≤ 1008) (pos : 0 < k) :
    decode ctx src true (1008+k+k) (Link.bits win (x++suffix k) k (k+k)) =
      some (x++suffix k++(dict++x)) := by
  have size : (x++suffix k).length = 1008 := by simp [a,suffix];omega
  have enough : k ≤ src.lz.size := by simp [had,b]
  have bound : Link.dist win (x++suffix k) k ≤ 67108860 := by rw [Link.dist,size];omega
  have got := Link.roundTrip ctx src win (by simp [Window.Valid,win]) rfl
    (by omega : 0 < (x++suffix k).length) (by omega) pos enough bound
    (by omega : 2 ≤ k+k) (by omega)
  rw [had,spill a b short,size,← Nat.add_assoc] at got
  exact got

theorem forgotten (a : x.length = k) (b : dict.length = k) (short : k ≤ 1008) :
    retain 1008 (x++suffix k++dict) = suffix k++dict := by
  rw [retain,List.append_assoc]
  have cut : (x++(suffix k++dict)).length-1008 = x.length := by simp [a,b,suffix];omega
  rw [cut,List.drop_left]

theorem minimum (dict : Bytes) (b : dict.length = k) (short : k ≤ 1008)
    (side : Bytes → Nat) (recover : Bytes → Nat → Bytes) (capacity : Nat)
    (bounded : ∀ xs : Bytes, xs.length = k → side xs < capacity)
    (correct : ∀ xs : Bytes, xs.length = k →
       recover (retain 1008 (xs++suffix k++dict)) (side xs) = xs) :
    2^(8*k) ≤ capacity := by
  apply (Numbering.word (8*k)).minimum (fun n => side (little k n.toNat)) _ capacity
    (fun _ => bounded _ (little_length ..))
  intro i j same
  have run (x : BitVec (8*k)) :
      recover (suffix k++dict) (side (little k x.toNat)) = little k x.toNat := by
    rw [← forgotten (little_length k x.toNat) b short]
    exact correct _ (little_length ..)
  have eq : little k i.toNat = little k j.toNat := (run i).symm.trans (by rw [same];exact run j)
  have fields := congrArg (fun z => value (unpack z)) eq
  simp only [unpack_little,value_low i.isLt,value_low j.isLt] at fields
  exact BitVec.eq_of_toNat_eq fields

theorem attained (k : Nat) (dict : Bytes) :
    let side := fun x : Bytes => value (unpack x)
    let recover := fun (_ : Bytes) (i : Nat) => little k i
    (∀ x : Bytes, x.length = k → side x < 2^(8*k)) ∧
    (∀ x : Bytes, x.length = k →
      recover (retain 1008 (x++suffix k++dict)) (side x) = x) := by
  dsimp only
  constructor
  · intro x len
    have h := value_bound (unpack x)
    rwa [unpack_length,len] at h
  · intro x len
    rw [little,← len,← unpack_length,low_value,pack_unpack]

end RCompress.Brotli.Rolling.Eviction
