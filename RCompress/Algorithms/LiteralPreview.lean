import RCompress.Cost.StreamBudget

namespace RCompress.Zstd.Literals
open Wire Huffman PrefixCode

/-- Price a stream with one byte-indexed width lookup per symbol.
    An absent symbol rules out reuse. -/
def scan (a : Array Nat) (total : Nat) : Bytes → Option Nat
  | [] => some total
  | x::xs =>
    let w := a[x.toNat]?.getD 0
    if w = 0 then none else scan a (total+w) xs

variable {b : Book} {xs : Bytes} {n : Nat}

theorem scan_exact (acc : Nat) :
    scan b.widths.toArray acc xs = some n ↔
      Supported b.alphabet xs ∧ n = acc + bodyBits b xs := by
  induction xs generalizing acc with
  | nil => simp [scan,Supported,bodyBits,spell,eq_comm]
  | cons x xs ih =>
    have head : Supported b.alphabet (x::xs) ↔
        0 < width b.widths x.toNat ∧ Supported b.alphabet xs := List.forall_mem_cons
    have size : bodyBits b (x::xs) = width b.widths x.toNat + bodyBits b xs := by
      simp only [bodyBits,Training.bits,Training.events,bill,List.map_cons,List.sum_cons]
    rw [scan]
    simp only [List.getElem?_toArray,head,size,width]
    split
    next zero => simp [zero]
    next live =>
      have pos := Nat.pos_of_ne_zero live
      rw [ih];simp [pos,Nat.add_assoc]

def preview (b : Book) (xs : Bytes) : Option Nat := do
  let a := b.widths.toArray
  if layout xs.length then
    let x ← scan a 0 (lane xs 0)
    let y ← scan a 0 (lane xs 1)
    let z ← scan a 0 (lane xs 2)
    let w ← scan a 0 (fourth xs)
    some (10 + x/8 + y/8 + z/8 + w/8)
  else
    let n ← scan a 0 xs
    some (n/8 + 1)

theorem parts (b : Book) (xs : Bytes) :
    Supported b.alphabet xs ↔
      Supported b.alphabet (lane xs 0) ∧ Supported b.alphabet (lane xs 1) ∧
      Supported b.alphabet (lane xs 2) ∧ Supported b.alphabet (fourth xs) := by
  have app (ys zs : Bytes) : Supported b.alphabet (ys ++ zs) ↔
      Supported b.alphabet ys ∧ Supported b.alphabet zs := by
    simp only [Supported,List.forall_mem_append]
  conv => lhs;arg 2;rw [← join xs]
  rw [app,app,app,and_assoc,and_assoc]

theorem preview_exact :
    preview b xs = some n ↔ Supported b.alphabet xs ∧
      n = (packStreams b (layout xs.length) xs).length := by
  by_cases yes : layout xs.length = true
  · simp only [preview,yes,↓reduceIte,Option.bind_eq_bind,Option.bind_eq_some_iff,scan_exact,
      Option.some.injEq,Nat.zero_add,four_size,streamSize,parts b xs]
    constructor
    · rintro ⟨x,⟨hx,rfl⟩,y,⟨hy,rfl⟩,z,⟨hz,rfl⟩,w,⟨hw,rfl⟩,eq⟩
      exact ⟨⟨hx,hy,hz,hw⟩,by omega⟩
    · rintro ⟨⟨hx,hy,hz,hw⟩,eq⟩
      exact ⟨_,⟨hx,rfl⟩,_,⟨hy,rfl⟩,_,⟨hz,rfl⟩,_,⟨hw,rfl⟩,by omega⟩
  · have no := Bool.eq_false_iff.mpr yes
    simp only [preview,no,Bool.false_eq_true,↓reduceIte,Option.bind_eq_bind,
      Option.bind_eq_some_iff,scan_exact,Option.some.injEq,Nat.zero_add,one_size,streamSize]
    constructor
    · rintro ⟨_,⟨h,rfl⟩,eq⟩;exact ⟨h,eq.symm⟩
    · rintro ⟨h,eq⟩;exact ⟨_,⟨h,rfl⟩,eq.symm⟩

end RCompress.Zstd.Literals
