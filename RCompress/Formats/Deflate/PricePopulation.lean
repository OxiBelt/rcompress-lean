import RCompress.Formats.Deflate.DFillModel

namespace RCompress.Deflate.Describe.Pulse.Nines
open Weighted

def weights := [4,9,10,5,6,7,6]

def Row.Big (x : Row) := x.r ≤ 2 ∧ x.toll ≤ 308

def Row.values (x : Row) := [x.q,x.a,x.b,x.c,x.d,x.e,x.v]

def row (r : Nat) : List Nat → Row
  | [q,a,b,c,d,e,v] => ⟨q,r,a,b,c,d,e,v⟩
  | _ => default

theorem form {n : Nat} {xs : List Nat} (ok : Fits weights n xs) :
    ∃ q a b c d e v, xs = [q,a,b,c,d,e,v] := by
  have length : xs.length = 7 := by rw [arity ok];rfl
  rcases xs with _|⟨q,_|⟨a,_|⟨b,_|⟨c,_|⟨d,_|⟨e,_|⟨v,_|rest⟩⟩⟩⟩⟩⟩⟩ <;> simp_all

theorem recover {n : Nat} {xs : List Nat} (ok : Fits weights n xs) (r : Nat) :
    (row r xs).r = r ∧ (row r xs).values = xs := by
  obtain ⟨_,_,_,_,_,_,_,rfl⟩ := form ok
  exact ⟨rfl,rfl⟩

theorem weight_ok {n r : Nat} {xs : List Nat} (ok : Fits weights n xs)
    (lo : r ≤ 2) (le : n + (if r = 0 then 0 else r+1) ≤ 308) :
    (row r xs).Big := by
  obtain ⟨_,_,_,_,_,_,_,rfl⟩ := form ok
  simp [weights,Fits,Weighted.cost] at ok
  refine ⟨lo,?_⟩
  by_cases zero : r = 0 <;> simp [Row.toll,row,zero] at le ⊢ <;> omega

abbrev Layer (n : Nat) := Weighted.Valid weights n

abbrev Source := Layer 308 ⊕ (Layer 306 ⊕ Layer 305)

def build : Source → Row
  | .inl x => row 0 x.val
  | .inr (.inl x) => row 1 x.val
  | .inr (.inr x) => row 2 x.val

theorem possible (x : Source) : (build x).Big := by
  rcases x with x|x|x <;> exact weight_ok x.property (by decide) (by decide)

end RCompress.Deflate.Describe.Pulse.Nines

namespace RCompress.Deflate.Describe.Pulse.Nines

theorem rows_injective (x y : Source) (eq : build x = build y) : x = y := by
  have digit := congrArg Row.r eq
  have tail := congrArg Row.values eq
  rcases x with x|x|x <;> rcases y with y|y|y <;>
    simp only [build,(recover x.property _).1,(recover y.property _).1,
      (recover x.property _).2,(recover y.property _).2] at digit tail
  all_goals first | contradiction | simp [Subtype.ext tail]

def listing : Numbering Source :=
  (Weighted.indexing weights 308).choice
    ((Weighted.indexing weights 306).choice (Weighted.indexing weights 305))

theorem populations : listing.count = 560294255 := by
  decide +kernel

theorem minimum {k : Nat} (f : Row → Nat)
    (separate : ∀ x y, x.Big → y.Big → f x = f y → x = y)
    (small : ∀ x, x.Big → f x < k) : 560294255 ≤ k := by
  rw [← populations]
  exact listing.minimum (fun x => f (build x))
    (fun x y eq => rows_injective x y (separate _ _ (possible x) (possible y) eq))
    k (fun x => small _ (possible x))

end RCompress.Deflate.Describe.Pulse.Nines

namespace RCompress.Deflate.Describe.Pulse.Nines

abbrev Low := Fin 3 × Weighted.Valid [1,1,1,1,1] 10 × Weighted.Valid [4,6] 308

def exceptions : Numbering Low :=
  (Numbering.numbers 3 (by decide)).pair
    ((Weighted.indexing [1,1,1,1,1] 10).pair (Weighted.indexing [4,6] 308))

theorem loss : exceptions.count = 18504486 := by decide +kernel

def Low.row (x : Low) : Row :=
  let (r,high,low) := x
  match high.val, low.val with
  | [a,b,c,d,e],[q,v] => ⟨q,r.val,a,b,c,d,e,v⟩
  | _,_ => default

def embed (x : Row) (ok : x.Big) (under : x.s < 11) : Low :=
  (⟨x.r,Nat.lt_succ_of_le ok.1⟩,
    ⟨[x.a,x.b,x.c,x.d,x.e],by
      unfold Row.s at under
      simp [Weighted.Fits,Weighted.cost];omega⟩,
    ⟨[x.q,x.v],by
      have cap := ok.2
      unfold Row.toll at cap
      simp [Weighted.Fits,Weighted.cost];omega⟩)

instance (x : Row) : Decidable x.Big := by unfold Row.Big;infer_instance

def fallback (x : Row) :=
  if ok : x.Big ∧ x.s < 11 then exceptions.rank (embed x ok.1 ok.2) else 0

theorem covers {x : Row} (ok : x.Big) (lt : x.s < 11) :
    fallback x < 18504486 ∧ Low.row (exceptions.unrank (fallback x)) = x := by
  have hold := And.intro ok lt
  rw [fallback,dite_eq_left hold,← loss,exceptions.decode]
  exact ⟨exceptions.bound _,rfl⟩

end RCompress.Deflate.Describe.Pulse.Nines

namespace RCompress.Deflate.Describe.Pulse.Nines
open RCompress.Deflate.Dynamic Joint

instance (x : Row) : Decidable x.Valid := by unfold Row.Valid;infer_instance

def Physical (b : Books) := CountsOK b ∧ ∃ bits, HeaderSpec .complete b bits

def Represents (k : Nat) (f : Books → Nat) :=
  (∀ b, Physical b → f b < k) ∧ ∀ a b, Physical a → Physical b → f a = f b →
    ∀ p, total p (group (batches (input a)) 9) = total p (group (batches (input b)) 9)

def tag (k : Nat) (f : Books → Nat) (x : Row) :=
  if ok : x.Valid then f (Row.book ok) else k + fallback x

theorem on_wire {x : Row} (ok : x.Valid) : Physical (Row.book ok) := by
  obtain ⟨bits,_,spec⟩ := Row.header ok
  exact ⟨(Row.valid ok).1,_,spec⟩

theorem failure {x : Row} (possible : x.Big) (small : ¬x.Valid) :
    fallback x < 18504486 ∧ Low.row (exceptions.unrank (fallback x)) = x := by
  apply covers possible
  unfold Row.Valid at small
  obtain ⟨_,_⟩ := possible
  omega

theorem lower {k : Nat} {f : Books → Nat} (ok : Represents k f) : 541789769 ≤ k := by
  have injective (x y : Row) (hx : x.Big) (hy : y.Big) (same : tag k f x = tag k f y) : x = y := by
    unfold tag at same
    split at same <;> split at same
    next a b =>
      have eq := ok.2 _ _ (on_wire a) (on_wire b) same
      have sameBank := (Pulse.all (by decide : 0 < 9) (by decide)).mpr eq
      rw [Row.visible a,Row.visible b] at sameBank
      exact Row.apart hx.1 hy.1 sameBank
    next a b => have := ok.1 _ (on_wire a);omega
    next a b => have := ok.1 _ (on_wire b);omega
    next a b =>
      have eq := Nat.add_left_cancel same
      rw [← (failure hx a).2,eq,(failure hy b).2]
  have small (x : Row) (big : x.Big) : tag k f x < k + 18504486 := by
    unfold tag
    split
    next good => have := ok.1 _ (on_wire good);omega
    next no => exact Nat.add_lt_add_left (failure big no).1 _
  have h := minimum (tag k f) injective small
  omega

theorem upper : Represents (2^30) (fun b => packed (batches (input b)) 9) := by
  refine ⟨fun b ok => (packed_span (total_widths ok.1) 9).1,?_⟩
  intro a b left right eq
  exact (Pulse.all (by decide : 0 < 9) (by decide)).mp ((bank_eq left.1 right.1 9).mp eq)

theorem bits (n : Nat) : (∃ f, Represents (2^n) f) ↔ 30 ≤ n := by
  constructor
  · rintro ⟨_,ok⟩
    apply Nat.le_of_not_gt
    intro small
    have lim := Nat.pow_le_pow_right (by decide : 0 < 2) (by omega : n ≤ 29)
    have := lower ok
    omega
  · intro le
    exact ⟨_,⟨fun b ok => Nat.lt_of_lt_of_le (upper.1 b ok)
      (Nat.pow_le_pow_right (by decide) le),upper.2⟩⟩

end RCompress.Deflate.Describe.Pulse.Nines

namespace RCompress.Deflate.Describe.Pulse.Nines

def rare (r : Nat) : List Row :=
  (Weighted.enumerate [1,1,1,1,1] 10).map fun xs => row r (0::xs ++ [0])

/-- Fix the five residue counts. Only q and v still vary.
    Each affordable q determines a contiguous range of v. -/
def rejected (x : Row) :=
  if x.toll > 308 then 0 else
    ((List.range ((308-x.toll)/4+1)).map fun q => (308-x.toll-4*q)/6+1).sum

def excluded (r : Nat) := ((rare r).map rejected).sum

theorem row_charge (x : Row) (q v : Nat) :
    ({x with q := q, v := v} : Row).toll =
      ({x with q := 0,v := 0} : Row).toll + 4*q + 6*v := by
  simp only [Row.toll]
  omega

end RCompress.Deflate.Describe.Pulse.Nines
