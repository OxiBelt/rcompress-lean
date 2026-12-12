import RCompress.Formats.Brotli.Code
import RCompress.Formats.Alphabet

namespace RCompress.Brotli
open Wire

def inserts : List Band :=
  (List.range 6).map (fun n => ⟨n,n,0⟩) ++ [
    ⟨6,7,1⟩,⟨8,9,1⟩,⟨10,13,2⟩,⟨14,17,2⟩,⟨18,25,3⟩,⟨26,33,3⟩,
    ⟨34,49,4⟩,⟨50,65,4⟩,⟨66,97,5⟩,⟨98,129,5⟩,⟨130,193,6⟩,⟨194,321,7⟩,
    ⟨322,577,8⟩,⟨578,1089,9⟩,⟨1090,2113,10⟩,⟨2114,6209,12⟩,
    ⟨6210,22593,14⟩,⟨22594,16799809,24⟩]

def copies : List Band :=
  (List.range 8).map (fun n => ⟨n+2,n+2,0⟩) ++ [
    ⟨10,11,1⟩,⟨12,13,1⟩,⟨14,17,2⟩,⟨18,21,2⟩,⟨22,29,3⟩,⟨30,37,3⟩,
    ⟨38,53,4⟩,⟨54,69,4⟩,⟨70,101,5⟩,⟨102,133,5⟩,⟨134,197,6⟩,⟨198,325,7⟩,
    ⟨326,581,8⟩,⟨582,1093,9⟩,⟨1094,2117,10⟩,⟨2118,16779333,24⟩]

def blockCounts : List Band := [
  ⟨1,4,2⟩,⟨5,8,2⟩,⟨9,12,2⟩,⟨13,16,2⟩,⟨17,24,3⟩,⟨25,32,3⟩,⟨33,40,3⟩,⟨41,48,3⟩,
  ⟨49,64,4⟩,⟨65,80,4⟩,⟨81,96,4⟩,⟨97,112,4⟩,⟨113,144,5⟩,⟨145,176,5⟩,
  ⟨177,208,5⟩,⟨209,240,5⟩,⟨241,304,6⟩,⟨305,368,6⟩,⟨369,496,7⟩,⟨497,752,8⟩,
  ⟨753,1264,9⟩,⟨1265,2288,10⟩,⟨2289,4336,11⟩,⟨4337,8432,12⟩,⟨8433,16624,13⟩,
  ⟨16625,16793840,24⟩]

theorem inserts_ok : Band.check 0 16799810 inserts = true := by decide +kernel
theorem copies_ok : Band.check 2 16779334 copies = true := by decide +kernel
theorem blocks_ok : Band.check 1 16793841 blockCounts = true := by decide +kernel

def band {lo hi : Nat} (bands : List Band) (ok : Band.check lo hi bands = true) (index : Nat) :
    Grammar Nat where
  accepts := Band.Extra bands index
  run := Band.parse bands index
  correct := by
    intro bits n tail
    rw [Band.parse_iff ok]
    simp only [Band.extra_iff ok]
    grind

structure Command where
  insert : Nat
  copy : Nat
  implicitDistance : Bool
  deriving DecidableEq, BEq, Repr

/-- Group coordinates of the eleven 8×8 squares in RFC 7932 §5. -/
def square : Nat → Nat × Nat
  | 0 | 2 => (0,0)
  | 1 | 3 => (0,1)
  | 4 => (1,0)
  | 5 => (1,1)
  | 6 => (0,2)
  | 7 => (2,0)
  | 8 => (1,2)
  | 9 => (2,1)
  | _ => (2,2)

def insertIndex (tag : Nat) := (square (tag/64)).1 * 8 + tag/8%8
def copyIndex (tag : Nat) := (square (tag/64)).2 * 8 + tag%8

def quadrant (i j : Nat) :=
  if i = 0 then if j = 0 then 2 else if j = 1 then 3 else 6
  else if i = 1 then if j = 0 then 4 else if j = 1 then 5 else 8
  else if j = 0 then 7 else if j = 1 then 9 else 10

def combine (i j : Nat) (implicitDistance : Bool) :=
  let cell := if implicitDistance then j/8 else quadrant (i/8) (j/8)
  64*cell + 8*(i%8) + j%8

theorem index_inverse {i j : Nat} (left : i < 24) (right : j < 24)
    {reuse : Bool} (enabled : reuse = true → i < 8 ∧ j < 16) :
    let t := combine i j reuse
    t < 704 ∧ insertIndex t = i ∧ copyIndex t = j ∧ decide (t < 128) = reuse := by
  have valid : (List.range 24).all (fun x => (List.range 24).all fun y =>
      [false,true].all fun flag =>
        let t := combine x y flag
        decide ((flag = true → x < 8 ∧ y < 16) →
          t < 704 ∧ insertIndex t = x ∧ copyIndex t = y ∧ decide (t < 128) = flag)) = true := by
    decide +kernel
  have row := List.all_eq_true.mp valid i (List.mem_range.mpr left)
  have col := List.all_eq_true.mp row j (List.mem_range.mpr right)
  exact of_decide_eq_true (List.all_eq_true.mp col reuse (by cases reuse <;> simp)) enabled

def commandLengths (tag : Nat) : Grammar Command := do
  let i ← band inserts inserts_ok (insertIndex tag)
  let j ← band copies copies_ok (copyIndex tag)
  return ⟨i,j,decide (tag < 128)⟩

def tagOf (c : Command) :=
  combine (Band.find c.insert inserts) (Band.find c.copy copies) c.implicitDistance

def tailOf (c : Command) := Band.tailBits inserts c.insert ++ Band.tailBits copies c.copy

def Command.Valid (c : Command) :=
  c.insert < 16799810 ∧ 2 ≤ c.copy ∧ c.copy < 16779334 ∧
  (c.implicitDistance = true → Band.find c.insert inserts < 8 ∧ Band.find c.copy copies < 16)

theorem command_roundtrip {c : Command} (ok : c.Valid) (rest : Bits) :
    tagOf c < 704 ∧ (commandLengths (tagOf c)).run (tailOf c ++ rest) = some (c,rest) := by
  obtain ⟨hi,lo,cap,allowed⟩ := ok
  have ll : Band.find c.insert inserts < 24 := Band.find_lt inserts_ok (Nat.zero_le _) hi
  have rr : Band.find c.copy copies < 24 := Band.find_lt copies_ok lo cap
  obtain ⟨fit,ii,jj,reuse⟩ := index_inverse ll rr allowed
  have one (r : Bits) : (band inserts inserts_ok (Band.find c.insert inserts)).run
      (Band.tailBits inserts c.insert ++ r) = some (c.insert,r) :=
    (Band.parse_iff inserts_ok).mpr ⟨Nat.zero_le _,hi,rfl,rfl⟩
  have two (r : Bits) : (band copies copies_ok (Band.find c.copy copies)).run
      (Band.tailBits copies c.copy ++ r) = some (c.copy,r) :=
    (Band.parse_iff copies_ok).mpr ⟨lo,cap,rfl,rfl⟩
  have selected : decide (tagOf c < 128) = c.implicitDistance := reuse
  change insertIndex (tagOf c) = _ at ii
  change copyIndex (tagOf c) = _ at jj
  exact ⟨fit, by simp [commandLengths,tailOf,ii,jj,one,two,selected]⟩

end RCompress.Brotli
