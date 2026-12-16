import RCompress.Formats.Deflate.Learned.LearnedEarly
import RCompress.Formats.Deflate.Learned.LearnedBlock

namespace RCompress.Deflate.Learned.Quote
open LZ Wave Wave.Joint RCompress.Wire PrefixCode

structure Tables where
  literal : Array Nat
  lengthFee : Array Nat
  offset : Array Nat

def reserve (width extraBits : Nat) := if width = 0 then 0 else width+extraBits

def lengthPrice (b : Model) (n : Nat) :=
  reserve (PrefixCode.width b.books.literals (lengthSymbol n)) (Band.selected lengths n).width

def distancePrice (b : Model) (j : Nat) :=
  reserve (Learned.width b.books j) (extra j)

def make (b : Model) : Tables :=
  ⟨((List.range 256).map (PrefixCode.width b.books.literals)).toArray,
   ((List.range 256).map (fun i => lengthPrice b (i+3))).toArray,
   ((List.range 30).map (distancePrice b)).toArray⟩

def combine (x y : Nat) := if 0 < min x y then x+y else 0

def read (a : Tables) : Token → Nat
  | .lit u => a.literal[u.toNat]?.getD 0
  | .copy d n => combine (a.lengthFee[n-3]?.getD 0)
      (a.offset[(Arithmetic.distance d).symbol]?.getD 0)

theorem sizes (b : Model) :
    (make b).literal.size = 256 ∧ (make b).lengthFee.size = 256 ∧
    (make b).offset.size = 30 := by simp [make]

theorem literal (b : Model) (u : UInt8) :
    read (make b) (.lit u) = PrefixCode.width b.books.literals u.toNat := by
  simp only [read,make,List.getElem?_toArray,List.getElem?_map,List.getElem?_range u.toNat_lt]
  rfl

theorem copy (b : Model) {d n : Nat} (hd : 1 ≤ d) (cap : d ≤ 32768)
    (lo : 3 ≤ n) (hi : n ≤ 258) :
    read (make b) (.copy d n) =
      combine (lengthPrice b n) (distancePrice b (symbol d)) := by
  have valid : symbol d < 30 := distance_range hd cap
  rw [read,Arithmetic.distance_eq hd cap]
  change combine ((make b).lengthFee[n-3]?.getD 0) ((make b).offset[symbol d]?.getD 0) = _
  simp only [make,List.getElem?_toArray,List.getElem?_map,List.getElem?_range valid,
    List.getElem?_range (show n-3 < 256 by omega),Option.map_some,Option.getD_some,
    Nat.sub_add_cancel lo]

theorem lit_width (b : Model) (i : Nat) :
    PrefixCode.width b.books.literals i ≤ 15 := by
  rw [← Reprice.literal_size]
  exact Training.word_limit b.books.left _

theorem len_width (b : Model) {n : Nat} (lo : 3 ≤ n) (hi : n ≤ 258) :
    lengthPrice b n ≤ 20 := by
  obtain ⟨v,idx,_⟩ := Band.locate lengths_valid lo (by omega)
  have maxL : lengths.all (fun x => decide (x.width ≤ 5)) := by decide +kernel
  have le : v.width ≤ 5 := of_decide_eq_true (List.all_eq_true.mp maxL _ (List.mem_of_getElem? idx))
  have short := lit_width b (lengthSymbol n)
  rw [lengthPrice,Band.selected_at idx,reserve]
  split <;> omega

theorem dist_width (b : Model) {j : Nat} (hi : j < 30) :
    distancePrice b j ≤ 28 := by
  rw [distancePrice,reserve]
  split
  · exact Nat.zero_le _
  next live => exact (bounds (b := b.books) (i := j) ⟨hi,Nat.pos_of_ne_zero live⟩).2

def Fits (a : Tables) :=
  (∀ x ∈ a.literal.toList, x < 2^4) ∧
  (∀ x ∈ a.lengthFee.toList, x < 2^5) ∧ (∀ x ∈ a.offset.toList, x < 2^5)

theorem fits (b : Model) : Fits (make b) := by
  simp only [Fits,make,List.toList_toArray,List.forall_mem_map,List.mem_range]
  refine ⟨fun i _ => Nat.lt_succ_of_le (lit_width b i),?_,?_⟩
  · intro i hi
    have := len_width b (n := i+3) (by omega) (by omega)
    omega
  · intro i hi
    have := dist_width b hi
    omega

def capacity (a : Tables) := 4*a.literal.size+5*a.lengthFee.size+5*a.offset.size

theorem space (b : Model) : capacity (make b) = 2454 := by
  rw [capacity,(sizes b).1,(sizes b).2.1,(sizes b).2.2]

end RCompress.Deflate.Learned.Quote
