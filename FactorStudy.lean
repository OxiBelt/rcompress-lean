import RCompress.StudyBase

open RCompress Wire PrefixCode Brotli Brotli.Run Brotli.Run.Aux

namespace Points

structure Row where
  mode : String
  wire : Description
  fields : Nat
  work : Nat
  deriving Inhabited, Repr

def decoder (r : Row) := r.fields+r.wire.commands
abbrev below (x y : Row) :=
  x.wire.bits.length ≤ y.wire.bits.length ∧ decoder x ≤ decoder y ∧ x.work ≤ y.work ∧
    (x.wire.bits.length < y.wire.bits.length ∨ decoder x < decoder y ∨ x.work < y.work)

def static (bs : List Piece) (name : String) (es : List Nat) : Option Row := do
  let o ← fixed es bs
  let h ← recode 0 0 bs o
  return ⟨name,h,o.es.length,2*bs.length⟩

def rawCost := Aux.branches + 4068
def factoredCost := Factor.attempts + Factor.joins + Factor.prices + Factor.openings

def single (bs : List Piece) (m : List Offer) (name : String) (work scale fee : Nat) : Option Row := do
  let o ← m.minOn? Offer.price
  let h ← recode scale fee bs o
  return ⟨name,h,o.es.length,work+19*bs.length⟩

def subMenu (bs : List Piece) (m : List Offer) (name : String) (rate : Nat) : Option Row :=
  let rows := m.filterMap fun o => do
    let h ← recode 0 rate bs o
    return Row.mk name h o.es.length (factoredCost+(18+m.length)*bs.length)
  rows.minOn? (fun r => r.wire.bits.length + rate*decoder r)

def rows (ds : List Nat) : Option (List Row) := do
  let bs := pieces 8 ds
  let left := Aux.candidates bs
  let right := Factor.menu bs
  let basic ← single bs left "grid" rawCost 0 0
  let optimized ← single bs right "shared" factoredCost 0 0
  let few ← single bs right "ties" factoredCost ds.length 1
  guard (basic.wire.bits.length == optimized.wire.bits.length &&
    few.wire.bits.length == optimized.wire.bits.length && few.wire.commands ≤ optimized.wire.commands)
  return [← static bs "raw" raw,← static bs "preset" preset,basic,optimized,few,
    ← subMenu bs right "fee1" 1,← subMenu bs right "fee4" 4,← subMenu bs right "fee16" 16]

def header := "source,part,mode,bits,fields,commands,search,decoder,frontier,sameBitsAsGrid"
def record (source part : String) (n : Nat) (ws : List Nat) : IO Unit := do
  let some choices := rows (trim ws) | throw <| IO.userError "schedule disagreement"
  let grid := choices[2]!.wire.bits
  for x in choices do
    let bits := x.wire.bits
    let some (c,[]) := (prefixCode n).run bits | throw <| IO.userError "invalid wire"
    unless (List.range n).all fun i => c.word i == word .shorterFirst ws i do
      throw <| IO.userError "changed canonical word"
    if bits.length < grid.length then throw <| IO.userError "smaller than optimal"
    let taken := !(choices.any fun y => decide (below y x))
    IO.println s!"{source},{part},{x.mode},{bits.length},{x.fields},{x.wire.commands},{x.work},{decoder x},{taken},{bits==grid}"

def examples : IO Unit := do
  IO.println header
  for i in [1:11] do
    record "constant" (toString i) 1128 (List.replicate (2^i) i)
    record "leading" (toString i) 1128 (List.replicate (1128-2^i) 0 ++ List.replicate (2^i) i)
  for n in [1:21] do
    record "gap" (toString n) 256 ([1]++List.replicate n 0++[1])

def corpus (file : String) : IO Unit := do
  IO.println header
  let input ← IO.FS.readBinFile file
  let name := (System.FilePath.mk file).fileName.getD file
  let segment (part : String) (xs : ByteArray) : IO Unit := do
    let ws := learned 15 256 (xs.toList.map UInt8.toNat)
    if used ws 15 == 32768 then record name part 256 ws
    else unless xs.toList.all (· == xs[0]!) do throw <| IO.userError "incomplete tree"
  segment "whole" input
  for start in [0:input.size:16384] do
    segment (toString start) (input.extract start (start+16384))
end Points

def main (args : List String) : IO Unit := do
  match args with
  | ["--examples"] => Points.examples
  | [file] => Points.corpus file
  | _ => throw <| IO.userError "FactorStudy --examples | file"
