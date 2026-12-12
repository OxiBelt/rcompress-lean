import RCompress.Formats.Brotli.Code

namespace RCompress.Brotli
open Wire PrefixCode

/-- RFC 7932 §3.5. These six codewords are listed in consumption order. -/
def smallWidth : Grammar Nat := do
  let x ← Grammar.field 2
  match x with
  | 0 => pure 0
  | 1 => pure 4
  | 2 => pure 3
  | _ =>
    if ← Grammar.bit then
      if ← Grammar.bit then pure 5 else pure 1
    else pure 2

def putSmall : Nat → Bits
  | 0 => [false,false]
  | 1 => [true,true,true,false]
  | 2 => [true,true,false]
  | 3 => [false,true]
  | 4 => [true,false]
  | _ => [true,true,true,true]

theorem small_roundtrip {n : Nat} (le : n ≤ 5) (tail : Bits) :
    smallWidth.run (putSmall n ++ tail) = some (n,tail) := by
  have h : n = 0 ∨ n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 := by omega
  rcases h with rfl | rfl | rfl | rfl | rfl | rfl <;> rfl

def clOrder : List Nat := [1,2,3,4,0,5,17,6,16,7,8,9,10,11,12,13,14,15]

def placeLengths (xs : List Nat) :=
  (List.range 18).map fun s => xs[clOrder.idxOf s]?.getD 0

def cost (depth width : Nat) := if width = 0 then 0 else 2^(depth-width)

def clLengths : Nat → Nat → Grammar (List Nat)
  | 0, _ => pure []
  | count+1, space => do
    if space = 0 then return []
    let v ← smallWidth
    let size := cost 5 v
    if space < size then Grammar.reject else
      let tail ← clLengths count (space-size)
      return v :: tail

def buildCL (skip : Nat) (entries : List Nat) : Option Code :=
  let widths := placeLengths (List.replicate skip 0 ++ entries)
  let active := (List.range 18).filter fun s => 0 < width widths s
  match active with
  | [one] => if skip + entries.length = 18 then some (.single one) else none
  | _ => complete 5 widths

def lengthCode (skip : Nat) : Grammar Code := do
  let fields ← clLengths (18-skip) 32
  Grammar.requireSome (buildCL skip fields)

/-- Each consecutive 16 or 17 replaces the preceding repeat amount.
    Only its increment should be appended. The most recent nonzero
    literal width survives runs of zeros. -/
structure Repetition where
  nonzero : Nat := 8
  tag : Nat := 0
  amount : Nat := 0
  deriving Repr, DecidableEq, BEq

structure Extension where
  width : Nat
  count : Nat
  next : Repetition
  deriving Repr, DecidableEq, BEq

def radix (sym : Nat) := if sym = 16 then 4 else 8
def old (r : Repetition) (sym : Nat) := if sym = r.tag then r.amount else 0

def extend (r : Repetition) (sym extra : Nat) : Extension :=
  if sym < 16 then ⟨sym,1,⟨if sym = 0 then r.nonzero else sym,0,0⟩⟩
  else
    let prev := old r sym
    let total := radix sym * (prev-2) + 3 + extra
    ⟨if sym = 16 then r.nonzero else 0,total-prev,⟨r.nonzero,sym,total⟩⟩

theorem positive (r : Repetition) (sym extra : Nat) : 0 < (extend r sym extra).count := by
  simp only [extend,radix]
  split
  · simp
  · simp only
    split <;> omega

theorem replaces (r : Repetition) (sym extra : Nat) (rep : 16 ≤ sym) :
    let e := extend r sym extra
    old r sym + e.count = radix sym * (old r sym - 2) + 3 + extra ∧
      e.next.amount = old r sym + e.count ∧ e.next.nonzero = r.nonzero := by
  have := positive r sym extra
  simp only [extend,Nat.not_lt.mpr rep,↓reduceIte] at *
  exact ⟨by omega,by omega,True.intro⟩

theorem chained_example :
    let a := extend {} 7 0
    let b := extend a.next 16 3
    let c := extend b.next 16 2
    a.count + b.count + c.count = 22 ∧ c.width = 7 ∧ c.next.amount = 21 := by decide +kernel

def readExtension (c : Code) (r : Repetition) : Grammar Extension := do
  let sym ← c.symbol
  if 17 < sym then Grammar.reject else
    let extra ← Grammar.field (if sym = 16 then 2 else if sym = 17 then 3 else 0)
    return extend r sym extra

def lengths (c : Code) (r : Repetition) (space : Nat) : Nat → Grammar (List Nat)
  | 0 => if space = 0 then pure [] else Grammar.reject
  | cap+1 => do
    if space = 0 then return []
    let e ← readExtension c r
    let slots := e.count * cost 15 e.width
    if e.width ≤ 15 ∧ 0 < e.count ∧ e.count ≤ cap+1 ∧ slots ≤ space then
      let tail ← lengths c e.next (space-slots) cap
      if e.count + tail.length ≤ cap+1 then
        return List.replicate e.count e.width ++ tail
      else Grammar.reject
    else Grammar.reject

def complex (limit skip : Nat) : Grammar Code := do
  let c ← lengthCode skip
  let widths ← lengths c {} 32768 limit
  Grammar.requireSome (complete 15 widths)

def prefixCode (limit : Nat) : Grammar Code := do
  let mode ← Grammar.field 2
  if mode = 1 then simple limit else complex limit mode

theorem read_simple {limit : Nat} {ids : List Nat} {skew : Bool} {c : Code}
    (count : 1 ≤ ids.length ∧ ids.length ≤ 4) (select : ids.length ≠ 4 → skew = false)
    (range : ∀ s ∈ ids, s < limit) (book : simpleBook limit ids skew = some c) (tail : Bits) :
    (prefixCode limit).run (low 2 1 ++ simpleBits limit ids skew ++ tail) = some (c,tail) := by
  simp only [prefixCode,Grammar.run_bind,Grammar.run_field,List.append_assoc,
    readLow_emit (by decide : 1 < 2^2),Option.bind_some,↓reduceIte,
    simple_read count select range book]

end RCompress.Brotli
