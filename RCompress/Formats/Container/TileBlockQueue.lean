import RCompress.Formats.Container.TileBlockDP

namespace RCompress.Container.Tiles.Blocks.Restart

def triangle : Nat → Nat
  | 0 => 0
  | n+1 => triangle n+(n+1)

theorem twice (n : Nat) : 2 * triangle n = n*(n+1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [triangle,Nat.mul_add,ih,Nat.succ_mul n (n+1+1),Nat.mul_succ n (n+1)]
    omega

theorem mono {i j : Nat} (le : i ≤ j) : triangle i ≤ triangle j := by
  induction le with
  | refl => exact Nat.le_refl _
  | step _ ih => rw [triangle];omega

structure Tag where
  blocks : Nat
  starts : Nat
  deriving DecidableEq, Repr, BEq

def Tag.Fits (d : Nat) (t : Tag) := t.starts < t.blocks ∧ t.blocks ≤ d
def Tag.number (t : Tag) := triangle (t.blocks-1)+t.starts
def Tag.info (c : Nat) (t : Tag) := (t.blocks,price c t.blocks t.starts)

def classify : Nat → Nat → Option Tag
  | 0,_ => none
  | d+1,i =>
    if i < triangle d then classify d i
    else if i < triangle (d+1) then some ⟨d+1,i-triangle d⟩ else none

variable {d i : Nat} {t : Tag}

theorem interval (ok : t.Fits d) : t.number < triangle d := by
  obtain ⟨x,y⟩ := ok
  apply Nat.lt_of_lt_of_le _ (mono y)
  cases z : t.blocks with
  | zero => omega
  | succ k =>
    rw [Tag.number,z,show triangle (k+1) = triangle k+(k+1) from rfl]
    rw [Nat.add_sub_cancel]
    omega

theorem decoded (ok : t.Fits d) : classify d t.number = some t := by
  induction d with
  | zero => unfold Tag.Fits at ok;omega
  | succ d ih =>
    by_cases small : t.blocks ≤ d
    · have lower : t.Fits d := ⟨ok.1,small⟩
      rw [classify,ite_eq_left (interval lower),ih lower]
    · have eq : t.blocks = d+1 := by unfold Tag.Fits at ok;omega
      have extra : t.number = triangle d+t.starts := by
        rw [Tag.number,eq,Nat.add_sub_cancel]
      rw [classify,ite_eq_right (by omega),ite_eq_left (interval ok),
        extra,Nat.add_sub_cancel_left,← eq]

theorem selected (hit : classify d i = some t) : t.Fits d ∧ t.number = i := by
  induction d with
  | zero => contradiction
  | succ d ih =>
    rw [classify] at hit
    split at hit
    next =>
      obtain ⟨⟨a,b⟩,eq⟩ := ih hit
      exact ⟨⟨a,by omega⟩,eq⟩
    next lo =>
      split at hit
      next hi =>
        cases hit
        rw [triangle] at hi
        exact ⟨⟨by simp only;omega,Nat.le_refl _⟩,by simp [Tag.number];omega⟩
      next => contradiction

theorem used (lt : i < triangle d) : ∃ t, classify d i = some t := by
  induction d with
  | zero => contradiction
  | succ d ih =>
    rw [classify]
    split
    next h => exact ih h
    next => exact ⟨_,rfl⟩

end RCompress.Container.Tiles.Blocks.Restart

namespace RCompress.Container.Tiles.Blocks.Restart

def describe (gs : List Word) : Tag := ⟨gs.length,hits gs⟩

def Chain (c d : Nat) (gs : List Word) :=
  Valid (previous c) c gs ∧ 0 < gs.length ∧ gs.length ≤ d

def query (c : Nat) (gs : List Word) := (gs.length,(emit (previous c) c gs).length)

theorem represents {c d : Nat} (ok : 4 ≤ c) {gs : List Word} (good : Chain c d gs) :
    (describe gs).Fits d ∧ (describe gs).info c = query c gs := by
  obtain ⟨valid,pos,le⟩ := good
  exact ⟨⟨show hits gs < gs.length by have := count gs;omega,le⟩,
    by rw [query,priced ok valid];rfl⟩

theorem full_range {c d : Nat} (ok : 4 ≤ c) {t : Tag} (good : t.Fits d) :
    ∃ gs, Chain c d gs ∧ describe gs = t := by
  obtain ⟨valid,size,h⟩ := examples ok good.1
  refine ⟨_,⟨valid,by rw [size];exact Nat.lt_of_le_of_lt (Nat.zero_le _) good.1,
    by rw [size];exact good.2⟩,?_⟩
  rw [describe,size,h]

theorem info_inj {c d : Nat} (ok : 4 ≤ c) {t u : Tag} (good : t.Fits d)
    (eq : t.info c = u.info c) : t = u := by
  obtain ⟨n,r⟩ := t
  obtain ⟨k,q⟩ := u
  change (n,price c n r) = (k,price c k q) at eq
  obtain ⟨rfl,h⟩ := Prod.mk.inj eq
  have positive : 0 < n := Nat.lt_of_le_of_lt (Nat.zero_le _) good.1
  have gap : 0 < delta c := by unfold delta;have := limits ok;omega
  rw [(different positive gap).mp h]

def Addresses (c d cap : Nat) :=
  ∃ (put : List Word → Nat) (get : Nat → Nat × Nat),
    ∀ gs, Chain c d gs → put gs < cap ∧ get (put gs) = query c gs

theorem required {c d cap : Nat} (ok : 4 ≤ c) (has : Addresses c d cap) :
    triangle d ≤ cap := by
  obtain ⟨put,get,law⟩ := has
  by_cases pos : 0 < triangle d
  · have all (i : Fin (triangle d)) :
        ∃ gs, Chain c d gs ∧ (describe gs).number = i.val := by
      obtain ⟨t,h⟩ := used i.isLt
      obtain ⟨good,eq⟩ := selected h
      obtain ⟨gs,valid,same⟩ := full_range ok good
      exact ⟨gs,valid,by rw [same,eq]⟩
    let row := fun i => (all i).choose
    have rows (i : Fin (triangle d)) : Chain c d (row i) ∧ (describe (row i)).number = i.val :=
      (all i).choose_spec
    apply (Numbering.numbers (triangle d) pos).minimum (fun i => put (row i)) _ _
      (fun i => (law _ (rows i).1).1)
    intro i j hit
    have a := represents ok (rows i).1
    have b := represents ok (rows j).1
    have eq := info_inj ok a.1 (a.2.trans (((law _ (rows i).1).2.symm.trans
      ((congrArg get hit).trans (law _ (rows j).1).2)).trans b.2.symm))
    exact Fin.ext (by rw [← (rows i).2,← (rows j).2,eq])
  · omega

theorem capacity {c : Nat} (ok : 4 ≤ c) (d cap : Nat) :
    Addresses c d cap ↔ triangle d ≤ cap := by
  refine ⟨required ok,fun le => ?_⟩
  refine ⟨fun gs => (describe gs).number,fun i => ((classify d i).getD ⟨0,0⟩).info c,?_⟩
  intro gs good
  obtain ⟨fit,same⟩ := represents ok good
  exact ⟨Nat.lt_of_lt_of_le (interval fit) le,by simp [decoded fit,same]⟩

end RCompress.Container.Tiles.Blocks.Restart

namespace RCompress.Container.Tiles.Blocks.Restart
open Wire

def width (d : Nat) := if triangle d ≤ 1 then 0 else (triangle d-1).log2+1

theorem width_eq (d w : Nat) : triangle d ≤ 2^w ↔ width d ≤ w := by
  rw [width]
  split
  next low => have := Nat.two_pow_pos w;omega
  next high => have := Nat.log2_lt (k := w) (n := triangle d-1) (by omega);omega

def writeTag (d : Nat) (t : Tag) := low (width d) t.number

def readTag (d : Nat) (bs : Bits) : Option (Tag × Bits) := do
  let (i,rest) ← readLow (width d) bs
  let t ← classify d i
  return (t,rest)

theorem tag_eq {d : Nat} {bs rest : Bits} {t : Tag} :
    readTag d bs = some (t,rest) ↔ t.Fits d ∧ bs = writeTag d t ++ rest := by
  constructor
  · intro hit
    rw [readTag] at hit
    simp only [Option.bind_eq_bind,Option.bind_eq_some_iff,Option.pure_def] at hit
    obtain ⟨⟨i,s⟩,raw,u,got,eq⟩ := hit
    cases eq
    dsimp only at got
    obtain ⟨ok,id⟩ := selected got
    exact ⟨ok,by rw [writeTag,id];exact (readLow_iff.mp raw).2⟩
  · rintro ⟨good,rfl⟩
    have bound := (width_eq d (width d)).mpr (Nat.le_refl _)
    rw [readTag,writeTag,readLow_emit (Nat.lt_of_lt_of_le (interval good) bound)]
    simp only [Option.bind_eq_bind,Option.bind_some,decoded good,Option.pure_def]

end RCompress.Container.Tiles.Blocks.Restart
