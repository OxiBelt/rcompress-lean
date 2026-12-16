import RCompress.Formats.Zstd.Huffman.Alternating.CompleteCost

namespace RCompress.Zstd.Huffman.Alternating
open Wire FSE

structure Cursor where
  left : Nat
  right : Nat
  bill : Nat
  deriving DecidableEq, Repr, BEq

abbrev Bank := Nat → Table.Index

def fee (idx : Table.Index) (y : Nat) : Option (Nat × Nat) := do
  let i := idx.partition.rank y
  let x ← idx.states[i]?
  return (x,(idx.partition.span i).width)

def start (b : Bank) (x y : Nat) : Option Cursor := do
  let p ← (b x).states[0]?
  let q ← (b y).states[0]?
  return ⟨p,q,0⟩

def advance (b : Bank) (x : Nat) (c : Cursor) : Option Cursor := do
  let (a,price) ← fee (b x) c.right
  return ⟨a,c.left,c.bill+price⟩

def forecast (b : Bank) : List Nat → Option Cursor
  | [] | [_] => none
  | [x,y] => start b x y
  | x::y::z::ws => do advance b x (← forecast b (y::z::ws))

theorem fee_eq (idx : Table.Index) (y : Nat) :
    fee idx y = (idx.lookup y).map (fun z => (z.1,z.2.length)) := by
  rw [fee,Table.Index.lookup]
  simp only [Option.bind_eq_bind,Option.map_bind,Function.comp_def,Option.pure_def,
    Option.map_some,high_length]

theorem fee_edge {t : Table} {i x k : Nat} {bits : Bits}
    (ok : t.Layout x) (e : t.Edge i x k bits) :
    fee (t.index x) k = some (i,bits.length) := by
  rw [fee_eq,Table.index_unique ok e];rfl

end RCompress.Zstd.Huffman.Alternating
