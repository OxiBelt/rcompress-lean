import RCompress.Algorithms.ThreeLabels
import RCompress.Cost.ZstdGuarantee
import RCompress.Formats.Zstd.Sizing

namespace RCompress.Experiments.ThreeWinners
open Zstd LZ

def alternation : Bytes := (List.range 33).map fun i => UInt8.ofNat (i%2)
def zeros (n : Nat) := List.replicate n (Token.lit 0)

def variants := [11,12,13,14,15]

def suffix (l : Nat) : List Token :=
  (alternation.take l).map Token.lit ++ [.copy 2 (26-l)] ++
    (alternation.take (15-l)).map Token.lit ++ [.copy 2 (l-8)]

def label (l : Nat) : Zstd.Quotient.Label :=
  let s := Zstd.Quotient.tally (Group.groups 0 (suffix l))
  ⟨s.state,s.bits⟩

theorem surviving :
    Zstd.Quotient.Frontier.prune label variants = [11,12,15] ∧
    variants.map label =
      [⟨⟨1,1⟩,20⟩,⟨⟨0,2⟩,20⟩,⟨⟨1,0⟩,21⟩,⟨⟨0,1⟩,21⟩,⟨⟨3,0⟩,20⟩] := by
  decide +kernel

theorem unprefixed : variants.all (fun l =>
    decide (LZ.decode Group.limits [] (suffix l) = some alternation)) = true := by decide +kernel

inductive Case where
  | a | b | c
  deriving Repr, DecidableEq

def casesToCheck := [Case.a,.b,.c]

def Case.lead : Case → List Token
  | .a => [.lit 0,.copy 1 3,.lit 0,.copy 1 3]
  | .b => zeros 5 ++ [.copy 5 3,.lit 0,.copy 1 5]
  | .c => zeros 2 ++ [.copy 1 3] ++ zeros 2 ++ [.copy 1 5] ++ zeros 2 ++ [.copy 1 5]

def Case.source (k : Case) : Bytes :=
  let n := match k with | .a => 8 | .b => 14 | .c => 19
  List.replicate n 0 ++ alternation

def Case.winner : Case → Nat
  | .a => 12
  | .b => 11
  | .c => 15

def Case.minimum : Case → Nat
  | .a => 38
  | .b => 42
  | .c => 44

def path (k : Case) (l : Nat) := k.lead ++ suffix l

theorem checked : casesToCheck.all (fun k => variants.all fun l =>
    decide (LZ.decode Group.limits [] (path k l) = some k.source)) = true := by
  decide +kernel

theorem inside (k : Case) : k ∈ casesToCheck := by cases k <;> simp [casesToCheck]

def parser (k : Case) (l : Nat) : Group.Source where
  tokens xs := if xs = k.source ∧ l ∈ variants then path k l else xs.map Token.lit
  valid xs := by
    split
    next yes =>
      rw [yes.1]
      exact LZ.decode_iff.mp (of_decide_eq_true
        (List.all_eq_true.mp (List.all_eq_true.mp checked k (inside k)) l yes.2))
    next => exact LZ.literals ..

def wire (k : Case) (l : Nat) :=
  Group.frame (Group.engine (parser k l) false) 131072 k.source

def size (k : Case) (l : Nat) :=
  let ts := path k l
  let lit := Zstd.Quotient.literalSize (Group.pool ts)
  let seq := Zstd.Quotient.sectionSize (Zstd.Quotient.tally (Group.groups 0 ts))
  9 + min (selectBlock true k.source).payload.length (lit+seq)

theorem sized (k : Case) {l : Nat} (mem : l ∈ variants) :
    (wire k l).length = size k l := by
  have endAt : Group.turns k.source (Group.width 131072) = 0 := by cases k <;> decide +kernel
  have head : plainHeader.bytes.length = 6 := by decide +kernel
  have small : k.source.length ≤ 131072 := by cases k <;> decide +kernel
  let p := parser k l
  have run := Group.projected p .rfc initial [] small
  have ok := (Group.section_ok false none run small).2.2.2.2
  have eq : p.tokens k.source = path k l := by simp [p,parser,mem]
  have fee := Zstd.Quotient.size_eq ok
  simp only [Group.optimize,Bool.false_eq_true,↓reduceIte,Group.sequences,eq] at fee
  rw [wire,Group.frame,List.length_append,head,Group.blocks_eq,endAt]
  simp only [Group.plan,Group.body,List.flatMap_cons,List.flatMap_nil,List.append_nil,
    Group.pick_size,Estimate.trial_length,Estimate.trial,Group.literals,Group.sequences,
    size,Zstd.Quotient.literal_eq,fee]
  unfold p at eq
  rw [eq,← Nat.add_assoc]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 6000000 in
theorem all_sizes : casesToCheck.all (fun k => variants.all fun l =>
    decide (size k l = k.minimum + if l = k.winner then 0 else 1)) = true := by
  decide +kernel

theorem unique (k : Case) {l : Nat} (mem : l ∈ variants) (different : l ≠ k.winner) :
    (wire k k.winner).length + 1 = (wire k l).length := by
  have hit : k.winner ∈ variants := by cases k <;> decide
  have ok := List.all_eq_true.mp all_sizes k (inside k)
  rw [sized k hit,sized k mem,of_decide_eq_true (List.all_eq_true.mp ok _ hit),
    of_decide_eq_true (List.all_eq_true.mp ok _ mem),ite_eq_left rfl,ite_eq_right different]

theorem correct (k : Case) (l : Nat) :
    Zstd.decode http k.source.length (wire k l) = some k.source :=
  Group.roundtrip _ _ .rfc (Nat.le_refl _)

end RCompress.Experiments.ThreeWinners
