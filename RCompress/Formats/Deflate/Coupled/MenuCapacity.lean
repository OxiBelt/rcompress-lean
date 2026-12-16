import RCompress.Formats.Deflate.Coupled.ReachableBytes

namespace RCompress.Deflate.Coupled.Band
open RCompress.Deflate.Dynamic RCompress.Deflate.Dynamic.Floor Wire PrefixCode

open RCompress.Deflate.Learned

def canUse (b : Model) (i : Nat) : Bool :=
  decide (0 < PrefixCode.width b.books.literals i) &&
  decide (b.bitCount [.lit (UInt8.ofNat i)] ≤ 96)

def available (bs : List Model) (i : Nat) : Bool := bs.any (fun b => canUse b i)
def coverage (bs : List Model) := (List.range 256).countP (available bs)

theorem validUse {b : Model} {x : UInt8} :
    canUse b x.toNat ↔ ∃ v k, Single x b v k ∧ v.length ≤ 12 := by
  simp only [canUse,Bool.and_eq_true,decide_eq_true_eq,UInt8.ofNat_toNat]
  constructor
  · rintro ⟨lit,cap⟩
    have ok := Coupled.realize (b := b) (x := x) lit
    exact ⟨_,_,ok,by have := (unique ok).2.2;omega⟩
  · rintro ⟨v,k,ok,cap⟩
    obtain ⟨on,eq,len⟩ := unique ok
    exact ⟨on,by omega⟩

theorem count_le_or {p q r : Nat → Bool} {xs : List Nat}
    (h : ∀ i ∈ xs, p i → q i ∨ r i) :
    xs.countP p ≤ xs.countP q + xs.countP r := by
  induction xs with
  | nil => simp
  | cons x xs ih =>
    have tail := ih (fun i e => h i (List.mem_cons_of_mem _ e))
    have head := h x List.mem_cons_self
    simp only [List.countP_cons]
    split <;> split <;> split <;> first | omega | grind

def activeAt (ws : List Nat) (i : Nat) := decide (0 < PrefixCode.width ws i)

theorem countActive {n : Nat} {ws : List Nat} (hi : n ≤ ws.length) :
    (List.range n).countP (activeAt ws) ≤ Floor.support ws := by
  induction n generalizing ws with
  | zero => simp
  | succ n ih =>
    cases ws with
    | nil => contradiction
    | cons x xs =>
      have le := ih (ws := xs) (by simp at hi;omega)
      have next : activeAt (x::xs) ∘ Nat.succ = activeAt xs := by
        funext i
        rfl
      rw [List.range_succ_eq_map,List.countP_cons,List.countP_map,next]
      have same : activeAt (x::xs) 0 = decide (0 < x) := rfl
      rw [same]
      simp only [Floor.support,List.countP_cons] at le ⊢
      omega

theorem priceCapacity (b : Model) :
    (List.range 256).countP (canUse b) ≤ 15 := by
  by_cases pos : 0 < (List.range 256).countP (canUse b)
  · obtain ⟨i,mem,h⟩ := List.countP_pos_iff.mp pos
    let x := UInt8.ofNat i
    have eq : x.toNat = i := by rw [UInt8.toNat_ofNat',Nat.mod_eq_of_lt (List.mem_range.mp mem)]
    rw [← eq,validUse] at h
    obtain ⟨v,k,wire,l⟩ := h
    obtain ⟨on,c,n⟩ := unique wire
    rw [charged,usedBits] at c
    have nmax := (necessary b.valid on (by rw [← c];omega)).2
    have stop : 0 < PrefixCode.width b.books.literals 256 := b.end_present
    have used := countActive (n := 257) (width_pos stop)
    rw [List.range_succ,List.countP_append,List.countP_cons_of_pos
      (show activeAt b.books.literals 256 = true from decide_eq_true stop)] at used
    have low : (List.range 256).countP (canUse b) ≤
        (List.range 256).countP (activeAt b.books.literals) +
        (List.range 256).countP (fun _ => false) :=
      count_le_or (fun _ _ hit => .inl (Bool.and_eq_true_iff.mp hit).1)
    simp only [List.countP_false,List.countP_nil,Function.const] at low used
    omega
  · omega

theorem menuBound (bs : List Model) : coverage bs ≤ 15*bs.length := by
  induction bs with
  | nil => simp [coverage,available]
  | cons b bs ih =>
    have step : coverage (b::bs) ≤ (List.range 256).countP (canUse b) + coverage bs := by
      apply count_le_or
      intro i _ h
      exact Bool.or_eq_true_iff.mp h
    have := priceCapacity b
    rw [List.length_cons]
    omega

end RCompress.Deflate.Coupled.Band
