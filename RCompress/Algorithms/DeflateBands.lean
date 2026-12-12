import RCompress.Formats.Deflate.Tables

/-! Both DEFLATE alphabets use logarithmic runs of equal-width bands,
    with a single endpoint exception at length 258. -/
namespace RCompress.Deflate.Arithmetic
open Wire

structure Code where
  symbol : Nat
  width : Nat
  extra : Nat
  deriving Repr, DecidableEq, BEq

def split (delta shift x : Nat) : Code :=
  let u := x-delta
  let w := u.log2-shift
  ⟨2^shift*w + u/2^w,w,u%2^w⟩

def distance := split 1 1
def length (n : Nat) := if n = 258 then Code.mk 28 0 0 else split 3 2 n

def Regular (delta shift i : Nat) (b : Band) :=
  delta ≤ b.base ∧ 2^shift*b.width ≤ i ∧
  b.base-delta = (i-2^shift*b.width) * 2^b.width ∧
  (b.width ≠ 0 → 2^(b.width+shift) ≤ b.base-delta) ∧
  b.last-delta < 2^(b.width+shift+1)

instance (d s i : Nat) (b : Band) : Decidable (Regular d s i b) := by
  unfold Regular;infer_instance

theorem regular {x delta shift i : Nat} {b : Band} (rule : Regular delta shift i b)
    (lo : b.base ≤ x) (hi : x ≤ b.last) (fits : x-b.base < 2^b.width) :
    split delta shift x = ⟨i,b.width,x-b.base⟩ := by
  obtain ⟨origin,base,space,lower,upper⟩ := rule
  have width : (x-delta).log2-shift = b.width := by
    by_cases z : x-delta = 0
    · have : b.width = 0 := by
        by_cases n : b.width = 0
        · exact n
        have h := lower n
        have s := Nat.two_pow_pos (b.width+shift)
        omega
      rw [z,this];simp
    · have lt := (Nat.log2_lt z).mpr
        (show x-delta < 2^(b.width+shift+1) by omega)
      by_cases nz : b.width = 0
      · omega
      have bound := (Nat.le_log2 z).mpr (show 2^(b.width+shift) ≤ x-delta by
        have := lower nz;omega)
      omega
  let q := i-2^shift*b.width
  have qr : (x-delta)/2^b.width = q ∧ (x-delta)%2^b.width = x-b.base := by
    apply (Nat.div_mod_unique (Nat.two_pow_pos _)).mpr
    rw [Nat.mul_comm (2^b.width)]
    exact ⟨by unfold q;omega,fits⟩
  simp only [split,width,qr.1,qr.2,q,Nat.add_sub_of_le base]

def Cell (table : List Band) (x : Nat) :=
  let b := Band.selected table x
  Code.mk (Band.find x table) b.width (x-b.base)

theorem distance_eq {x : Nat} (lo : 1 ≤ x) (hi : x ≤ 32768) :
    distance x = Cell offsets x := by
  have table : offsets.zipIdx.all (fun z => decide (Regular 1 1 z.2 z.1)) = true :=
    by decide +kernel
  obtain ⟨b,idx,a,c,fits⟩ := Band.locate distances_valid lo (by omega)
  have mem : (b,Band.find x offsets) ∈ offsets.zipIdx :=
    List.mem_iff_getElem?.mpr ⟨Band.find x offsets,by rw [List.getElem?_zipIdx,idx];simp⟩
  have shape := of_decide_eq_true (List.all_eq_true.mp table _ mem)
  simp only [Cell,Band.selected_at idx]
  exact regular shape a c fits

theorem length_eq {x : Nat} (lo : 3 ≤ x) (hi : x ≤ 258) :
    length x = Cell lengths x := by
  by_cases special : x = 258
  · subst x;decide +kernel
  have table : lengths.zipIdx.all (fun z =>
      decide (z.1.base < 258 → Regular 3 2 z.2 z.1)) = true := by decide +kernel
  obtain ⟨b,idx,a,c,fits⟩ := Band.locate lengths_valid lo (by omega)
  have mem : (b,Band.find x lengths) ∈ lengths.zipIdx :=
    List.mem_iff_getElem?.mpr ⟨Band.find x lengths,by rw [List.getElem?_zipIdx,idx];simp⟩
  have shape : Regular 3 2 (Band.find x lengths) b :=
    of_decide_eq_true (List.all_eq_true.mp table _ mem) (show b.base < 258 by omega)
  simp only [Cell,Band.selected_at idx,length,special,↓reduceIte]
  exact regular shape a c fits

end RCompress.Deflate.Arithmetic
