import RCompress.Algorithms.PackedIDs

namespace RCompress.Zstd.Huffman.Fields
open Wire PrefixCode Numerals Forward

inductive Plan where
  | regular (x : Storage)
  | packed (x : Dense)

def Plan.lookup : Plan → Nat → Reservoir
  | .regular x => x.read
  | .packed x => x.field

def Plan.size : Plan → Nat
  | .regular x => x.amount
  | .packed x => x.size

def independentSize (b : Book) := (11*b.widths.length+7)/8
def sharedSize (b : Book) := b.widths.length + 2*b.depth
def variableSize (b : Book) :=
  2 + (bits (distinct b.widths)*b.widths.length+7)/8 + 2*b.depth

def plan (b : Book) :=
  if variableSize b < min (sharedSize b) (independentSize b) then Plan.packed (dense b)
  else Plan.regular (compact b)

theorem minimumSize (b : Book) :
    (plan b).size = min (variableSize b) (min (sharedSize b) (independentSize b)) := by
  rw [plan];split
  next smaller => rw [Plan.size,dense_size,Nat.min_eq_left (Nat.le_of_lt smaller)];rfl
  next larger => rw [Plan.size,amount,Nat.min_eq_right (Nat.le_of_not_lt larger)];rfl

theorem bound {b : Book} (ok : Rich b) : (plan b).size ≤ 278 := by
  rw [minimumSize]
  apply Nat.le_trans (Nat.min_le_right ..)
  rw [sharedSize,independentSize,← amount]
  exact limit278 ok

def Plan.Agrees (p : Plan) (b : Book) := ∀ i, p.lookup i = Numerals.lookup (table b) i

theorem precise {b : Book} (ok : Rich b) : (plan b).Agrees b := by
  intro i
  rw [plan]
  split
  · exact dense_eq ok i
  · exact result ok i

def Plan.push (p : Plan) (s : Descending) (x : UInt8) :=
  s.packed (Descending.narrow (p.lookup x.toNat))

theorem Plan.fold {p : Plan} {b : Book} (same : p.Agrees b) (s : Descending) (xs : Bytes) :
    xs.foldl p.push s = xs.foldl (pushByte (byteTable b)) s := by
  have step : p.push = pushByte (byteTable b) := by
    funext state x
    rw [Plan.push,same,pushByte,byteTable,Array.getElem?_map,Option.getD_map];rfl
  rw [step]

def Plan.emit (p : Plan) (xs : Bytes) (phase : Nat) :=
  (xs.foldl p.push (Descending.start phase)).output

theorem stream {p : Plan} {b : Book} (ok : Rich b) (same : p.Agrees b) (xs : Bytes) (phase : Nat) :
    p.emit xs phase = Forward.emit (table b) phase xs := by
  rw [Plan.emit,Plan.fold same]
  exact sameScalar ok.1 xs phase

def Plan.write (p : Plan) (xs : Bytes) : Ticket → Bytes
  | .one a => p.emit xs a
  | .four a b c d =>
    joinFour (p.emit (Literals.lane xs 0) a) (p.emit (Literals.lane xs 1) b)
      (p.emit (Literals.lane xs 2) c) (p.emit (Literals.fourth xs) d)

theorem exactOutput {p : Plan} {b : Book} (ok : Rich b) (same : p.Agrees b)
    (xs : Bytes) (ticket : Ticket) : p.write xs ticket = ticket.write (table b) xs := by
  cases ticket <;> simp only [Plan.write,Ticket.write,stream ok same]

theorem optimalOutput {b : Book} (ok : Rich b) (xs : Bytes) (four : Bool) :
    (plan b).write xs (exactTicket b xs four) = Literals.packStreams b four xs := by
  rw [exactOutput ok (precise ok),written]

def tall : Book := ⟨witness 11,11,(possible 11 (by decide) (by decide)).1⟩

theorem sharp : Rich tall ∧
    min (variableSize tall) (min (sharedSize tall) (independentSize tall)) = 278 := by
  unfold Rich Compact tall
  decide +kernel

theorem sparse :
    let b : Book := ⟨1 :: List.replicate 254 0 ++ [1],1,by decide +kernel⟩
    Rich b ∧ independentSize b = 352 ∧ sharedSize b = 258 ∧ variableSize b = 68 := by
  unfold Rich Compact
  decide +kernel

end RCompress.Zstd.Huffman.Fields
