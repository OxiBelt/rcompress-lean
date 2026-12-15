import RCompress.Formats.Container.TileBlockTrade

namespace RCompress.Container.Tiles.Blocks.Restart

def lead : Word → Bool
  | some _ :: _ => true
  | _ => false

def hits (gs : List Word) := gs.tail.countP lead

def fixedWidth (c : Nat) := Range.bits 1 c
def shortWidth (c : Nat) := Range.bits c c
def longWidth (c : Nat) := Range.bits (c-3) c

def delta (c : Nat) := longWidth c - shortWidth c

def price (cap m r : Nat) :=
  if m = 0 then 0 else fixedWidth cap + (m-1)*shortWidth cap + r*delta cap

theorem order {c : Nat} (ok : 4 ≤ c) :
    shortWidth c ≤ longWidth c ∧ longWidth c ≤ fixedWidth c :=
  ⟨Range.cheaper (by omega) _,Range.cheaper (by omega) _⟩

theorem first {c : Nat} (ok : 4 ≤ c) (x : Word) (xs : List Word) (live : 0 < span x) :
    Range.bits (previous c (x::xs)) c = shortWidth c + (lead x).toNat*delta c := by
  have h := (order ok).1
  rcases x with _|⟨_|b,x⟩
  · contradiction
  · simp [previous,size,span,lead,shortWidth]
  · rw [previous,show size (some b) = 4 from rfl,
      show c+1-4 = c-3 by omega,lead,Bool.toNat_true,Nat.one_mul,delta]
    change longWidth c = _
    omega

theorem priced {c : Nat} (ok : 4 ≤ c) {gs : List Word} (valid : Valid (previous c) c gs) :
    (emit (previous c) c gs).length = price c gs.length (hits gs) := by
  induction gs with
  | nil => rfl
  | cons g gs ih =>
    have cost := ih valid.2
    rw [emit,List.length_append,cost,Range.send,Wire.low_length]
    cases gs with
    | nil =>
      simp [price,hits,previous,fixedWidth]
    | cons x xs =>
      have live : 0 < span x := Nat.le_trans (smallest ok xs) valid.2.1.1
      rw [first ok _ _ live]
      simp only [price,List.length_cons,Nat.add_one_ne_zero,↓reduceIte,hits,List.tail_cons,
        List.countP_cons,Nat.add_sub_cancel,Nat.add_mul,Nat.one_mul]
      cases lead x <;> simp <;> omega

theorem count (gs : List Word) : hits gs ≤ gs.length-1 := by
  rw [← List.length_tail]
  exact List.countP_le_length

end RCompress.Container.Tiles.Blocks.Restart

namespace RCompress.Container.Tiles.Blocks.Restart

def blank (c : Nat) : Word := List.replicate c none
def marked (c : Nat) : Word := some false :: blank (c-4)

theorem limit {c : Nat} (ok : 4 ≤ c) (gs : List Word) : previous c gs ≤ c := by
  rcases gs with _|⟨_|⟨t,x⟩,gs⟩
  · exact Nat.le_trans (by decide : 1 ≤ 4) ok
  · exact Nat.le_trans (by decide : 1 ≤ 4) ok
  · have := limits t;rw [previous];omega

theorem saturated {c : Nat} (ok : 4 ≤ c) {gs : List Word} (all : ∀ g ∈ gs, span g = c) :
    Valid (previous c) c gs := by
  induction gs with
  | nil => trivial
  | cons x xs ih =>
    obtain ⟨head,tail⟩ := List.forall_mem_cons.mp all
    rw [Valid,Range.Legal,head]
    exact ⟨⟨limit ok xs,Nat.le_refl _⟩,ih tail⟩

def exampleOf (c m r : Nat) :=
  blank c :: (List.replicate r (marked c) ++ List.replicate (m-1-r) (blank c))

theorem examples {c m r : Nat} (ok : 4 ≤ c) (le : r < m) :
    let gs := exampleOf c m r
    Valid (previous c) c gs ∧ gs.length = m ∧ hits gs = r := by
  have clear : lead (blank c) = false := by
    cases c with
    | zero => omega
    | succ c => rfl
  have a : span (blank c) = c := Group.repeated _
  have b : span (marked c) = c := by
    rw [marked,span,blank,Group.repeated]
    omega
  refine ⟨saturated ok ?_,?_,?_⟩
  · intro g mem
    simp only [exampleOf,List.mem_cons,List.mem_append,List.mem_replicate] at mem
    rcases mem with rfl|⟨_,rfl⟩|⟨_,rfl⟩ <;> assumption
  · simp only [exampleOf,List.length_cons,List.length_append,List.length_replicate];omega
  · simp [hits,exampleOf,List.countP_replicate,clear,show lead (marked c) = true from rfl]

theorem different {c m i j : Nat} (pos : 0 < m) (active : 0 < delta c) :
    price c m i = price c m j ↔ i = j := by
  rw [price,price,ite_eq_right (by omega),ite_eq_right (by omega)]
  exact ⟨fun h => Nat.eq_of_mul_eq_mul_right active (Nat.add_left_cancel h),by rintro rfl;rfl⟩

end RCompress.Container.Tiles.Blocks.Restart

namespace RCompress.Container.Tiles.Blocks.Restart
open Aggregate

theorem plain (c : Nat) : Range.cardinal c c = Tiles.count c := by
  rw [Range.cardinal,offset,Nat.add_sub_cancel_left]

theorem double {c : Nat} (ok : 4 ≤ c) :
    2*Tiles.count c ≤ Range.cardinal (c-3) c := by
  obtain ⟨k,rfl⟩ : ∃ k, c = k+4 := ⟨c-4,by omega⟩
  have a := Register.monotone (i := k) (j := k+1) (by omega)
  have b := Register.monotone (i := k) (j := k+2) (by omega)
  have step := recurrence k
  rw [Range.cardinal,show k+4-3 = k+1 by omega]
  rw [offset,offset,offset,offset]
  omega

theorem upper (n : Nat) : Tiles.count (n+4+4) ≤ 8*Tiles.count (n+4) := by
  induction n using words.induct with
  | case1 | case2 | case3 | case4 => decide +kernel
  | case5 n left right =>
    change Tiles.count (n+4+4+4) ≤ 8*Tiles.count (n+4+4)
    have eq := recurrence (n+4+4)
    have eq' := recurrence (n+4)
    simp only [Nat.add_assoc,Nat.reduceAdd] at eq eq' left right ⊢
    omega

theorem full {c : Nat} (ok : 4 ≤ c) :
    Range.cardinal 1 c ≤ 4*Tiles.count c := by
  have a : Tiles.count (c+4) ≤ 8*Tiles.count c := by
    obtain ⟨k,rfl⟩ : ∃ k, c = k+4 := ⟨c-4,by omega⟩
    exact upper k
  have eq : 2 * offset (c+1) + 1 = Tiles.count (c+4) := Aggregate.cost (c+1)
  unfold Range.cardinal
  omega

theorem limits {c : Nat} (ok : 4 ≤ c) :
    shortWidth c + 1 ≤ longWidth c ∧ longWidth c ≤ fixedWidth c ∧
    fixedWidth c ≤ shortWidth c+2 := by
  have lo : Tiles.count c ≤ 2^shortWidth c := by rw [← plain];exact Range.bounded ..
  have hi := Range.bounded (c-3) c
  have size := Nat.le_trans (double ok) hi
  have live := positive c
  refine ⟨?_,(order ok).2,?_⟩
  · unfold longWidth
    generalize eq : Range.bits (c-3) c = t at *
    cases t with
    | zero => omega
    | succ t =>
      rw [Nat.pow_succ] at size
      apply Nat.succ_le_succ
      rw [shortWidth,← Range.fits,plain]
      omega
  · rw [fixedWidth,← Range.fits,Nat.pow_add]
    have := full ok
    omega

end RCompress.Container.Tiles.Blocks.Restart

namespace RCompress.Container.Tiles.Blocks.Restart

def LengthCode (c m capacity : Nat) :=
  ∃ (write : List Word → Nat) (read : Nat → Nat),
    ∀ gs, Valid (previous c) c gs → gs.length = m →
      write gs < capacity ∧ read (write gs) = (emit (previous c) c gs).length

theorem minimum {c m : Nat} (ok : 4 ≤ c) (pos : 0 < m) (capacity : Nat) :
    LengthCode c m capacity ↔ m ≤ capacity := by
  constructor
  · rintro ⟨write,read,correct⟩
    let input (i : Fin m) := exampleOf c m i.val
    have law (i : Fin m) : write (input i) < capacity ∧
        read (write (input i)) = price c m i.val := by
      obtain ⟨a,b,d⟩ := examples ok i.isLt
      obtain ⟨le,eq⟩ := correct _ a b
      rw [priced ok a,b,d] at eq
      exact ⟨le,eq⟩
    apply (Numbering.numbers m pos).minimum (fun i => write (input i)) _ _
      (fun i => (law i).1)
    intro i j eq
    have d : 0 < delta c := by unfold delta;have := limits ok;omega
    exact Fin.ext ((different pos d).mp
      ((law i).2.symm.trans ((congrArg read eq).trans (law j).2)))
  · intro le
    refine ⟨hits,price c m,?_⟩
    intro gs valid size
    have h := count gs
    rw [priced ok valid,size]
    exact ⟨by omega,rfl⟩

end RCompress.Container.Tiles.Blocks.Restart
