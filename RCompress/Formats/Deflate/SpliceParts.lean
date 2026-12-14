import RCompress.Formats.Deflate.SplicePiece
import RCompress.Algorithms.Credit.SpanTransfer

namespace RCompress.Deflate.Splice
open Wire LZ

inductive Parts (rule : Dynamic.Rule) : List Piece → List Token → Prop
  | nil : Parts rule [] []
  | cons {a ps ts us} : Spells rule a ts → Parts rule ps us → Parts rule (a::ps) (ts++us)

def encode (pos : Nat) : List Piece → Bits
  | [] => []
  | a::ps =>
    let b := a.bits pos ps.isEmpty
    b ++ encode (pos+b.length) ps

def Original (pos : Nat) : List Piece → Prop
  | [] => True
  | a::ps => a.origin pos ∧ Original (pos+(a.bits pos ps.isEmpty).length) ps

variable {rule : Dynamic.Rule} {pos w : Nat} {ps qs : List Piece} {ts us : List Token}
    {h x y : Bytes}

theorem Parts.append (a : Parts rule ps ts) (b : Parts rule qs us) :
    Parts rule (ps++qs) (ts++us) := by
  induction a with
  | nil => exact b
  | cons first _ ih => rw [List.cons_append,List.append_assoc];exact .cons first ih

theorem Parts.valid (ok : Parts rule ps ts) (nonempty : ps ≠ []) (pos : Nat) :
    Live.Path rule pos .entry (encode pos ps) ts := by
  induction ok generalizing pos with
  | nil => contradiction
  | @cons a ps ts us one more ih =>
    rw [encode]
    cases ps with
    | nil =>
      cases more
      have endAt : Live.Path rule (pos+(a.bits pos true).length) (Live.finish true) [] [] :=
        Live.ended.mpr ⟨rfl,rfl⟩
      exact Live.UnitBlock.then_path (write one pos true) endAt
    | cons b ps =>
      exact Live.UnitBlock.then_path (write one pos false) (ih (by simp) _)

def Emits (rule : Dynamic.Rule) (w : Nat) (h x : Bytes) (ps : List Piece) :=
  ∃ ts, Parts rule ps ts ∧ Expands (Fused.policy w) h ts x

theorem prepend {p : Limits} (ok : Expands p h ts x) (g : Bytes) :
    Expands p (g++h) ts x := by
  obtain ⟨kinds,need,limit⟩ := Credit.possible.mp ⟨_,ok⟩
  refine Credit.transfer ok kinds limit ?_
  rw [Credit.suffix,Nat.sub_eq_zero_of_le need]
  simp [show retain 0 g = [] by simp [retain]]

theorem Emits.combine (a : Emits rule w h x ps) (b : Emits rule w [] y qs) :
    Emits rule w h (x++y) (ps++qs) := by
  obtain ⟨_,path,ok⟩ := a
  obtain ⟨_,rest,next⟩ := b
  have later := prepend next (h++x)
  rw [List.append_nil] at later
  exact ⟨_,path.append rest,expands_append.mpr ⟨_,_,ok,later,rfl⟩⟩

theorem Emits.stream (ok : Emits rule w h x ps) (nonempty : ps ≠ []) :
    Stream rule w h x (pack (encode 0 ps)) := by
  obtain ⟨_,parts,valid⟩ := ok
  exact (Live.path_stream _ _ _ _ _ (parts.valid nonempty _) valid).pack

end RCompress.Deflate.Splice
