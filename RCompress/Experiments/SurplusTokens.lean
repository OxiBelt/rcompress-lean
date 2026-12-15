import RCompress.Cost.SupportSeparation
import RCompress.Cost.AliasPremium
import RCompress.Formats.Deflate.WirePath

namespace RCompress.Deflate.Surplus
open LZ Wire RCompress.Deflate.Dynamic

def digitBlock (k : Nat) :=
  (List.range 14).flatMap (fun i => List.replicate (k*scales i) (UInt8.ofNat i))

def matchesAt (k n : Nat) := List.replicate k (Token.copy 1 257) ++ [.copy 1 n]

def symbols (k : Nat) (merged : Bool) :=
  ((digitBlock k).map Token.lit) ++ matchesAt k (if merged then 257 else 258)

theorem sum_repeat (a n : Nat) : (List.replicate n a).sum = n*a := by
  induction n with
  | zero => simp
  | succ n ih => rw [List.replicate_succ,List.sum_cons,ih,Nat.succ_mul];omega

theorem digit_length (k : Nat) : (digitBlock k).length = k*32766 := by
  have factor (xs : List Nat) :
      (xs.map (fun i => (List.replicate (k*scales i) (UInt8.ofNat i)).length)).sum =
        k * (xs.map scales).sum := by
    induction xs with
    | nil => simp
    | cons x xs ih =>
      rw [List.map_cons,List.sum_cons,List.length_replicate,ih,List.map_cons,List.sum_cons,Nat.mul_add]
  rw [digitBlock,List.length_flatMap,factor,show ((List.range 14).map scales).sum = 32766 by decide +kernel]

theorem expansion (k : Nat) (h : Bytes) (seed : 0 < h.length) :
    ∃ out, Expands limits h (matchesAt k 258) out ∧ out.length = 257*k+258 := by
  have step (n : Nat) (ok : 3 ≤ n ∧ n ≤ 258) (b : Bytes) (haveSeed : 0 < b.length) :
      ∃ x, Step limits b (.copy 1 n) x :=
    Credit.legal.mpr ⟨⟨by decide,by omega,ok⟩,haveSeed,show 1 ≤ 32768 by decide⟩
  induction k generalizing h with
  | zero =>
    obtain ⟨x,run⟩ := step 258 (by decide) _ seed
    refine ⟨x++[],.cons run (.nil _),?_⟩
    rw [List.append_nil,run.size];rfl
  | succ k ih =>
    obtain ⟨x,run⟩ := step 257 (by decide) _ seed
    obtain ⟨y,next,len⟩ := ih (h++x) (by rw [List.length_append];omega)
    rw [matchesAt,List.replicate_succ,List.cons_append]
    refine ⟨_,.cons run next,?_⟩
    rw [List.length_append,run.size,len,Token.size];omega

attribute [local irreducible] digitBlock

theorem follow (k : Nat) (h : Bytes) (seed : 0 < h.length) :
    ∃ out, Expands limits [] (h.map Token.lit ++ matchesAt k 258) out ∧
      out.length = h.length + (257*k+258) := by
  obtain ⟨xs,tail,length⟩ := expansion k h seed
  refine ⟨h++xs,expands_append.mpr ⟨h,xs,literals limits [] h,tail,rfl⟩,?_⟩
  rw [List.length_append,length]

theorem realized {k : Nat} (pos : 0 < k) :
    ∃ out, Expands limits [] (symbols k false) out ∧ out.length = k*33023+258 := by
  have seed : 0 < (digitBlock k).length := by rw [digit_length];omega
  have filled := follow k _ seed
  rw [digit_length,show k*32766+(257*k+258) = k*33023+258 by omega] at filled
  exact filled

theorem proxy (k : Nat) :
    Variant.Learn.sample true (symbols k false) = symbols k true := by
  have lit : Variant.Learn.mapToken true ∘ Token.lit = Token.lit := rfl
  simp [Variant.Learn.sample,symbols,matchesAt,List.map_append,List.map_replicate,
    lit,Variant.Learn.mapToken]

theorem one (k : Nat) : Variant.count258 (symbols k false) = 1 := by
  have digits (xs : Bytes) (us : List Token) :
      Variant.count258 (xs.map Token.lit ++ us) = Variant.count258 us := by
    induction xs <;> simp [Variant.count258, *]
  rw [symbols,digits]
  simp only [Bool.false_eq_true,↓reduceIte,matchesAt]
  induction k with
  | zero => rfl
  | succ k ih => rw [List.replicate_succ,List.cons_append,Variant.count258,ite_eq_right (by decide)]
                 exact ih

end RCompress.Deflate.Surplus
